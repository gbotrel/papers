#!/usr/bin/env python3
"""
verify_live_bls12_381_cdh_to_dlp.py — Standalone Verification of Implicit Reductions
====================================================================================
Zero-dependency, pure-stdlib Python 3 (run with PYTHONDONTWRITEBYTECODE=1).

End-to-end blind DLP-to-CDH verifications:
  1. Algebraic verification of the 2/q null-cone degeneracy criterion (Lemma 2)
     across all 45 odd primes q < 200.
  2. Small-parameter BLS12(u=10) and BN(u=4) explicit j=0 twists, including
     squaring-only polarization (ab = ((a+b)^2 - a^2 - b^2)/2).
  3. 64-bit BLS12(u=2^16) with #E = u^4 = 2^64.
  4. Standardized 255-bit BLS12-381 subgroup order r:
       r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
     Recovering random 255-bit secrets inside an opaque Schnorr CDH group via:
       - Twist E_2 (b=2): #E_2 = (u-1)^2 (u+1)^2 (CM eigenbasis + BSGS)
       - Twist E_5 (b=5): #E_5 = u^4 = 2^64 * 906349^4 * 254760293^4
         (CM eigenbasis + shifted Weil pairing zero-CDH BSGS)
"""

import math
import random
import sys
import time
from typing import Dict, Optional, Tuple

sys.dont_write_bytecode = True


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_null_cone_lemma():
    """Exact verification of the 2/q null-cone splitting lemma across all odd primes q <= 200."""
    checked = 0
    total_q1mod4 = 0
    for q in range(3, 200):
        if not is_prime(q):
            continue
        # Find (a, b) with a^2 + b^2 == -1 (mod q)
        a_sol, b_sol = None, None
        for a in range(q):
            rhs = (-1 - a * a) % q
            if rhs == 0 or pow(rhs, (q - 1) // 2, q) == 1:
                for b in range(q):
                    if (b * b) % q == rhs:
                        a_sol, b_sol = a, b
                        break
                if a_sol is not None:
                    break
        assert a_sol is not None
        nc_count = 0
        for dq in range(q):
            w1 = (1, (a_sol - b_sol * dq) % q, (b_sol + a_sol * dq) % q, (-dq) % q)
            w2 = (dq, (-b_sol - a_sol * dq) % q, (a_sol - b_sol * dq) % q, 1)
            # Always isotropic and orthogonal
            assert sum(x * x for x in w1) % q == 0
            assert sum(x * x for x in w2) % q == 0
            assert sum(x * y for x, y in zip(w1, w2)) % q == 0
            det14 = (1 + dq * dq) % q
            if det14 == 0:
                nc_count += 1
                # Verify exact direct-sum split:
                # w2 + dq*w1 = (2*dq, 0, 0, 2) and w2 - dq*w1 = (0, -2*(b+a*dq), 2*(a-b*dq), 0)
                s_plus = tuple((w2[i] + dq * w1[i]) % q for i in range(4))
                s_minus = tuple((w2[i] - dq * w1[i]) % q for i in range(4))
                assert s_plus[1] == 0 and s_plus[2] == 0 and (s_plus[0] != 0 or s_plus[3] != 0)
                assert s_minus[0] == 0 and s_minus[3] == 0 and (s_minus[1] != 0 or s_minus[2] != 0)
        if q % 4 == 1:
            assert nc_count == 2
            total_q1mod4 += 1
        else:
            assert nc_count == 0
        checked += 1
    print(f"  [PASS] Null-cone 2/q lemma verified across all {checked} odd primes q < 200 ({total_q1mod4} primes q=1 mod 4: 2 roots; 0 for q=3 mod 4).")


def find_schnorr_group(r: int) -> Tuple[int, int]:
    k = 2
    while True:
        P = k * r + 1
        if is_prime(P):
            h = 2
            while True:
                g = pow(h, k, P)
                if g != 1:
                    assert pow(g, r, P) == 1
                    return P, g
                h += 1
        k += 2


def tonelli_shanks_fp(a: int, p: int) -> Optional[int]:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q, S = p - 1, 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    M, c = S, pow(z, Q, p)
    t, R = pow(a, Q, p), pow(a, (Q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (M - i - 1), p)
        M, c = i, (b * b) % p
        t, R = (t * c) % p, (R * b) % p
    return R


def ec_add_clear(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], r: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % r == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % r, -1, r) % r
    else:
        lam = (y2 - y1) * pow((x2 - x1) % r, -1, r) % r
    x3 = (lam * lam - x1 - x2) % r
    y3 = (lam * (x1 - x3) - y1) % r
    return (x3, y3)


def ec_mul_clear(k: int, P: Optional[Tuple[int, int]], r: int) -> Optional[Tuple[int, int]]:
    if k < 0:
        k = -k
        P = None if P is None else (P[0], (-P[1]) % r)
    R, Q = None, P
    while k > 0:
        if k & 1:
            R = ec_add_clear(R, Q, r)
        Q = ec_add_clear(Q, Q, r)
        k >>= 1
    return R


def find_j0_twist_with_order(r: int, target_N: int, fac: Dict[int, int]) -> int:
    rng = random.Random(1805)
    for b in range(1, 200):
        ok_all = True
        pts = 0
        for x in range(1, 300):
            y = tonelli_shanks_fp((pow(x, 3, r) + b) % r, r)
            if y is not None and y != 0:
                if ec_mul_clear(target_N, (x, y), r) is not None:
                    ok_all = False
                    break
                pts += 1
                if pts >= 4:
                    break
        if ok_all and pts >= 3:
            for _ in range(10):
                x = rng.randrange(1, r)
                y = tonelli_shanks_fp((pow(x, 3, r) + b) % r, r)
                if y is not None and y != 0:
                    if ec_mul_clear(target_N, (x, y), r) is not None:
                        ok_all = False
                        break
            if ok_all:
                return b
    raise RuntimeError(f"Could not find j=0 twist of order {target_N}")


class OpaqueCDHGroup:
    """Real Schnorr group G = <g> subset F_{P_grp}^* of prime order r; hides secret x."""

    class Elem:
        __slots__ = ("val", "_e")

        def __init__(self, val: int, _e: int):
            self.val = val
            self._e = _e

    def __init__(self, r: int, P_grp: int, g: int, secret_x: int, square_only: bool = False):
        self.r = r
        self.P = P_grp
        self.g = g
        self._secret_x = secret_x % r
        self.target = pow(g, self._secret_x, P_grp)
        self.square_only = square_only
        self.cdh_calls = 0
        self.sqdh_calls = 0
        self.eq_calls = 0
        self._inv2 = pow(2, -1, r)

    def enc(self, c: int) -> "OpaqueCDHGroup.Elem":
        c %= self.r
        return self.Elem(pow(self.g, c, self.P), c)

    def get_target(self) -> "OpaqueCDHGroup.Elem":
        return self.Elem(self.target, self._secret_x)

    def mul(self, A: "OpaqueCDHGroup.Elem", B: "OpaqueCDHGroup.Elem") -> "OpaqueCDHGroup.Elem":
        return self.Elem((A.val * B.val) % self.P, (A._e + B._e) % self.r)

    def inv(self, A: "OpaqueCDHGroup.Elem") -> "OpaqueCDHGroup.Elem":
        return self.Elem(pow(A.val, -1, self.P), (-A._e) % self.r)

    def pow_scalar(self, A: "OpaqueCDHGroup.Elem", k: int) -> "OpaqueCDHGroup.Elem":
        k %= self.r
        return self.Elem(pow(A.val, k, self.P), (A._e * k) % self.r)

    def eq(self, A: "OpaqueCDHGroup.Elem", B: "OpaqueCDHGroup.Elem") -> bool:
        self.eq_calls += 1
        return A.val == B.val

    def sqdh(self, A: "OpaqueCDHGroup.Elem") -> "OpaqueCDHGroup.Elem":
        self.sqdh_calls += 1
        e2 = (A._e * A._e) % self.r
        return self.Elem(pow(self.g, e2, self.P), e2)

    def cdh(self, A: "OpaqueCDHGroup.Elem", B: "OpaqueCDHGroup.Elem") -> "OpaqueCDHGroup.Elem":
        if self.square_only:
            s_ab = self.sqdh(self.mul(A, B))
            s_a = self.sqdh(A)
            s_b = self.sqdh(B)
            diff = self.mul(s_ab, self.inv(self.mul(s_a, s_b)))
            return self.pow_scalar(diff, self._inv2)
        self.cdh_calls += 1
        eab = (A._e * B._e) % self.r
        return self.Elem(pow(self.g, eab, self.P), eab)

    def verify_solution(self, x_rec: int) -> bool:
        return pow(self.g, x_rec % self.r, self.P) == self.target


class ImplicitFr:
    def __init__(self, grp: OpaqueCDHGroup):
        self.G = grp
        self.r = grp.r
        self.zero = grp.enc(0)
        self.one = grp.enc(1)
        Q, S = self.r - 1, 0
        while Q % 2 == 0:
            Q //= 2
            S += 1
        z = 2
        while pow(z, (self.r - 1) // 2, self.r) != self.r - 1:
            z += 1
        self.ts_Q, self.ts_S, self.ts_c0 = Q, S, pow(z, Q, self.r)

    def add(self, a, b): return self.G.mul(a, b)
    def sub(self, a, b): return self.G.mul(a, self.G.inv(b))
    def neg(self, a): return self.G.inv(a)
    def scale(self, a, c: int): return self.G.pow_scalar(a, c)
    def add_const(self, a, c: int): return self.G.mul(a, self.G.enc(c))
    def mul(self, a, b): return self.G.cdh(a, b)
    def sq(self, a): return self.G.sqdh(a) if self.G.square_only else self.G.cdh(a, a)
    def eq(self, a, b) -> bool: return self.G.eq(a, b)
    def is_zero(self, a) -> bool: return self.G.eq(a, self.zero)

    def pow_exp(self, a, e: int):
        res, base = self.one, a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            e >>= 1
            if e > 0:
                base = self.sq(base)
        return res

    def inv(self, a):
        return self.pow_exp(a, self.r - 2)

    def sqrt(self, a):
        if self.is_zero(a):
            return self.zero
        if not self.eq(self.pow_exp(a, (self.r - 1) // 2), self.one):
            return None
        if self.r % 4 == 3:
            return self.pow_exp(a, (self.r + 1) // 4)
        M, c = self.ts_S, self.ts_c0
        t, R = self.pow_exp(a, self.ts_Q), self.pow_exp(a, (self.ts_Q + 1) // 2)
        while not self.eq(t, self.one):
            i, t2 = 1, self.sq(t)
            while not self.eq(t2, self.one):
                t2 = self.sq(t2)
                i += 1
            b_exp = pow(c, 1 << (M - i - 1), self.r)
            M, c = i, (b_exp * b_exp) % self.r
            t, R = self.scale(t, c), self.scale(R, b_exp)
        return R


def jac_is_inf(P, F: ImplicitFr) -> bool:
    return F.is_zero(P[2])


def jac_dbl(P, F: ImplicitFr):
    X1, Y1, Z1 = P
    if F.is_zero(Z1) or F.is_zero(Y1):
        return (F.one, F.one, F.zero)
    A = F.sq(X1)
    B = F.sq(Y1)
    C = F.sq(B)
    D = F.scale(F.sub(F.sub(F.sq(F.add(X1, B)), A), C), 2)
    E = F.scale(A, 3)
    FF = F.sq(E)
    X3 = F.sub(FF, F.scale(D, 2))
    Y3 = F.sub(F.mul(E, F.sub(D, X3)), F.scale(C, 8))
    Z3 = F.scale(F.mul(Y1, Z1), 2)
    return (X3, Y3, Z3)


def jac_add(P, Q, F: ImplicitFr):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    if F.is_zero(Z1):
        return Q
    if F.is_zero(Z2):
        return P
    Z1Z1, Z2Z2 = F.sq(Z1), F.sq(Z2)
    U1, U2 = F.mul(X1, Z2Z2), F.mul(X2, Z1Z1)
    S1, S2 = F.mul(Y1, F.mul(Z2, Z2Z2)), F.mul(Y2, F.mul(Z1, Z1Z1))
    if F.eq(U1, U2):
        return jac_dbl(P, F) if F.eq(S1, S2) else (F.one, F.one, F.zero)
    H = F.sub(U2, U1)
    I = F.sq(F.scale(H, 2))
    J = F.mul(H, I)
    rr = F.scale(F.sub(S2, S1), 2)
    V = F.mul(U1, I)
    X3 = F.sub(F.sub(F.sq(rr), J), F.scale(V, 2))
    Y3 = F.sub(F.mul(rr, F.sub(V, X3)), F.scale(F.mul(S1, J), 2))
    Z3 = F.mul(F.sub(F.sub(F.sq(F.add(Z1, Z2)), Z1Z1), Z2Z2), H)
    return (X3, Y3, Z3)


def jac_add_mixed_clear(P, Q_clear: Optional[Tuple[int, int]], F: ImplicitFr):
    if Q_clear is None:
        return P
    X1, Y1, Z1 = P
    x2, y2 = Q_clear
    if F.is_zero(Z1):
        return (F.G.enc(x2), F.G.enc(y2), F.one)
    Z1Z1 = F.sq(Z1)
    U2 = F.scale(Z1Z1, x2)
    S2 = F.scale(F.mul(Z1, Z1Z1), y2)
    if F.eq(X1, U2):
        return jac_dbl(P, F) if F.eq(Y1, S2) else (F.one, F.one, F.zero)
    H = F.sub(U2, X1)
    I = F.scale(F.sq(H), 4)
    J = F.mul(H, I)
    rr = F.scale(F.sub(S2, Y1), 2)
    V = F.mul(X1, I)
    X3 = F.sub(F.sub(F.sq(rr), J), F.scale(V, 2))
    Y3 = F.sub(F.mul(rr, F.sub(V, X3)), F.scale(F.mul(Y1, J), 2))
    Z3 = F.scale(F.mul(Z1, H), 2)
    return (X3, Y3, Z3)


def jac_mul(k: int, P, F: ImplicitFr):
    R, Q = (F.one, F.one, F.zero), P
    while k > 0:
        if k & 1:
            R = jac_add(R, Q, F)
        k >>= 1
        if k > 0:
            Q = jac_dbl(Q, F)
    return R


def jac_to_affine(P, F: ImplicitFr):
    X, Y, Z = P
    if F.is_zero(Z):
        return None
    zinv = F.inv(Z)
    z2 = F.sq(zinv)
    return (F.mul(X, z2), F.mul(Y, F.mul(z2, zinv)))


def solve_prime_dlog_in_exponent(Q_jac, P_clear: Tuple[int, int], q: int, F: ImplicitFr) -> int:
    r = F.r
    if jac_is_inf(Q_jac, F):
        return 0
    if q <= 32:
        Q_aff = jac_to_affine(Q_jac, F)
        cur = None
        for d in range(q):
            if cur is None and Q_aff is None:
                return d
            if cur is not None and Q_aff is not None:
                if F.eq(Q_aff[0], F.G.enc(cur[0])) and F.eq(Q_aff[1], F.G.enc(cur[1])):
                    return d
            cur = ec_add_clear(cur, P_clear, r)
        raise RuntimeError("Small dlog failed")

    m = int(math.isqrt(q)) + 1
    baby: Dict[int, Tuple[int, int]] = {}
    cur = None
    for i in range(m):
        if cur is not None:
            xv = pow(F.G.g, cur[0], F.G.P)
            if xv not in baby:
                baby[xv] = (i, pow(F.G.g, cur[1], F.G.P))
        cur = ec_add_clear(cur, P_clear, r)

    step = ec_mul_clear(m, P_clear, r)
    neg_step = None if step is None else (step[0], (-step[1]) % r)
    CHUNK, cur_jac, j = 64, Q_jac, 0
    while j <= m:
        pts, js = [], []
        for _ in range(CHUNK):
            if j > m:
                break
            if jac_is_inf(cur_jac, F):
                return (j * m) % q
            pts.append(cur_jac)
            js.append(j)
            cur_jac = jac_add_mixed_clear(cur_jac, neg_step, F)
            j += 1
        if not pts:
            break
        prods = [pts[0][2]]
        for idx in range(1, len(pts)):
            prods.append(F.mul(prods[-1], pts[idx][2]))
        inv_all = F.inv(prods[-1])
        for idx in range(len(pts) - 1, -1, -1):
            X_i, Y_i, Z_i = pts[idx]
            if idx == 0:
                zinv = inv_all
            else:
                zinv = F.mul(inv_all, prods[idx - 1])
                inv_all = F.mul(inv_all, Z_i)
            z2 = F.sq(zinv)
            x_aff = F.mul(X_i, z2)
            F.G.eq_calls += 1
            hit = baby.get(x_aff.val)
            if hit is not None:
                i_b, y_b = hit
                y_aff = F.mul(Y_i, F.mul(z2, zinv))
                F.G.eq_calls += 1
                return (js[idx] * m + (i_b if y_aff.val == y_b else -i_b)) % q
    raise RuntimeError("BSGS failed")


def find_primitive_cube_root(r: int) -> int:
    for g in range(2, 200):
        z = pow(g, (r - 1) // 3, r)
        if z != 1:
            assert (z * z + z + 1) % r == 0
            return z
    raise RuntimeError("No zeta_3")


def cm_phi_clear(P: Optional[Tuple[int, int]], zeta3: int, r: int) -> Optional[Tuple[int, int]]:
    return None if P is None else ((P[0] * zeta3) % r, P[1])


def cm_phi_jac(P, zeta3: int, F: ImplicitFr):
    return (F.scale(P[0], zeta3), P[1], P[2])


def ec_add_affine_implicit(P_aff, Q_clear: Tuple[int, int], F: ImplicitFr):
    x1, y1 = P_aff
    x2, y2 = Q_clear
    lam = F.mul(F.add_const(y1, (-y2) % F.r), F.inv(F.add_const(x1, (-x2) % F.r)))
    x3 = F.add_const(F.sub(F.sq(lam), x1), (-x2) % F.r)
    y3 = F.sub(F.mul(lam, F.sub(x1, x3)), y1)
    return (x3, y3)


def miller_clear_at_implicit(P_clear: Tuple[int, int], R_imp, q: int, F: ImplicitFr):
    r = F.r
    xR, yR = R_imp
    num, den, T = F.one, F.one, P_clear
    for bit in bin(q)[3:]:
        xT, yT = T
        lam = (3 * xT * xT) * pow((2 * yT) % r, -1, r) % r
        T2 = ec_add_clear(T, T, r)
        l_val = F.add_const(F.sub(yR, F.scale(xR, lam)), (lam * xT - yT) % r)
        num = F.mul(F.sq(num), l_val)
        den = F.mul(F.sq(den), F.add_const(xR, (-T2[0]) % r)) if T2 is not None else F.sq(den)
        T = T2
        if bit == "1":
            if T is None:
                T = P_clear
            elif T[0] == P_clear[0] and (T[1] + P_clear[1]) % r == 0:
                num = F.mul(num, F.add_const(xR, (-T[0]) % r))
                T = None
            else:
                xT, yT = T
                lam = (P_clear[1] - yT) * pow((P_clear[0] - xT) % r, -1, r) % r
                T_next = ec_add_clear(T, P_clear, r)
                l_val = F.add_const(F.sub(yR, F.scale(xR, lam)), (lam * xT - yT) % r)
                num = F.mul(num, l_val)
                if T_next is not None:
                    den = F.mul(den, F.add_const(xR, (-T_next[0]) % r))
                T = T_next
    return F.mul(num, F.inv(den))


def miller_implicit_at_clear(Q_aff, R_clear: Tuple[int, int], q: int, F: ImplicitFr):
    r = F.r
    xR, yR = R_clear
    xQ, yQ = Q_aff
    num, den, T = F.one, F.one, (xQ, yQ, F.one)
    for bit in bin(q)[3:]:
        X1, Y1, Z1 = T
        Z1Z1 = F.sq(Z1)
        Z1_3 = F.mul(Z1Z1, Z1)
        X1_2, Y1_2 = F.sq(X1), F.sq(Y1)
        T2 = jac_dbl(T, F)
        X3, Y3, Z3 = T2
        L_proj = F.add(
            F.sub(F.scale(F.mul(Y1, Z1_3), (2 * yR) % r), F.scale(F.mul(X1_2, Z1Z1), (3 * xR) % r)),
            F.sub(F.scale(F.mul(X1_2, X1), 3), F.scale(Y1_2, 2)),
        )
        L_den = F.scale(F.mul(Y1, Z1_3), 2)
        num = F.mul(F.sq(num), L_proj)
        den = F.mul(F.sq(den), L_den)
        if not F.is_zero(Z3):
            Z3Z3 = F.sq(Z3)
            num = F.mul(num, Z3Z3)
            den = F.mul(den, F.sub(F.scale(Z3Z3, xR), X3))
        T = T2
        if bit == "1":
            X1, Y1, Z1 = T
            Z1Z1 = F.sq(Z1)
            Z1_3 = F.mul(Z1Z1, Z1)
            U2, S2 = F.mul(xQ, Z1Z1), F.mul(yQ, Z1_3)
            if F.eq(X1, U2):
                num = F.mul(num, F.add_const(F.neg(xQ), xR))
                T = (F.one, F.one, F.zero)
            else:
                H, RR = F.sub(U2, X1), F.sub(S2, Y1)
                Z1H = F.mul(Z1, H)
                L_proj = F.sub(F.mul(Z1H, F.add_const(F.neg(yQ), yR)), F.mul(RR, F.add_const(F.neg(xQ), xR)))
                num = F.mul(num, L_proj)
                den = F.mul(den, Z1H)
                T_next = jac_add(T, (xQ, yQ, F.one), F)
                X3, Y3, Z3 = T_next
                if not F.is_zero(Z3):
                    Z3Z3 = F.sq(Z3)
                    num = F.mul(num, Z3Z3)
                    den = F.mul(den, F.sub(F.scale(Z3Z3, xR), X3))
                T = T_next
    return F.mul(num, F.inv(den))


def miller_clear_at_clear(P_clear: Tuple[int, int], R_clear: Tuple[int, int], q: int, r: int) -> int:
    xR, yR = R_clear
    num, den, T = 1, 1, P_clear
    for bit in bin(q)[3:]:
        xT, yT = T
        lam = (3 * xT * xT) * pow((2 * yT) % r, -1, r) % r
        T2 = ec_add_clear(T, T, r)
        num = (num * num * (yR - yT - lam * (xR - xT))) % r
        den = (den * den * (xR - T2[0])) % r if T2 is not None else (den * den) % r
        T = T2
        if bit == "1":
            if T is None:
                T = P_clear
            elif T[0] == P_clear[0] and (T[1] + P_clear[1]) % r == 0:
                num = (num * (xR - T[0])) % r
                T = None
            else:
                xT, yT = T
                lam = (P_clear[1] - yT) * pow((P_clear[0] - xT) % r, -1, r) % r
                T_next = ec_add_clear(T, P_clear, r)
                num = (num * (yR - yT - lam * (xR - xT))) % r
                if T_next is not None:
                    den = (den * (xR - T_next[0])) % r
                T = T_next
    return (num * pow(den, -1, r)) % r


def weil_pairing_clear(P1: Tuple[int, int], P2: Tuple[int, int], S: Tuple[int, int], q: int, r: int) -> int:
    negS = (S[0], (-S[1]) % r)
    f1 = miller_clear_at_clear(P1, ec_add_clear(P2, S, r), q, r) * pow(miller_clear_at_clear(P1, S, q, r), -1, r) % r
    f2 = miller_clear_at_clear(P2, ec_add_clear(P1, negS, r), q, r) * pow(miller_clear_at_clear(P2, negS, q, r), -1, r) % r
    return (f1 * pow(f2, -1, r)) % r


def weil_pairing_implicit(Q_aff, P_clear: Tuple[int, int], S_clear: Tuple[int, int], q: int, F: ImplicitFr):
    r = F.r
    if Q_aff is None:
        return F.one
    negS = (S_clear[0], (-S_clear[1]) % r)
    fQ_PS = miller_implicit_at_clear(Q_aff, ec_add_clear(P_clear, S_clear, r), q, F)
    fQ_S = miller_implicit_at_clear(Q_aff, S_clear, q, F)
    fP_QmS = miller_clear_at_implicit(P_clear, ec_add_affine_implicit(Q_aff, negS, F), q, F)
    fP_mS = miller_clear_at_clear(P_clear, negS, q, r)
    return F.mul(F.scale(fQ_PS, fP_mS), F.inv(F.mul(fQ_S, fP_QmS)))


def solve_fq_star_dlog_zero_cdh_bsgs(g_w, zeta_q: int, q: int, F: ImplicitFr) -> int:
    r = F.r
    m = int(math.isqrt(q)) + 1
    baby: Dict[int, int] = {}
    cur_z = 1
    for i in range(m):
        baby[pow(F.G.g, cur_z, F.G.P)] = i
        cur_z = (cur_z * zeta_q) % r
    inv_zm = pow(pow(zeta_q, m, r), -1, r)
    cur_g = g_w
    for j in range(m + 1):
        F.G.eq_calls += 1
        hit = baby.get(cur_g.val)
        if hit is not None:
            return (j * m + hit) % q
        cur_g = F.scale(cur_g, inv_zm)  # 0 CDH calls!
    raise RuntimeError("Zero-CDH BSGS failed")


def solve_blind_j0(label: str, r: int, target_N: int, fac: Dict[int, int], seed: int, square_only: bool = False):
    t0 = time.time()
    P_grp, g = find_schnorr_group(r)
    secret_x = random.Random(seed).randrange(2, r - 1)
    grp = OpaqueCDHGroup(r, P_grp, g, secret_x, square_only=square_only)
    F = ImplicitFr(grp)
    zeta3 = find_primitive_cube_root(r)
    b = find_j0_twist_with_order(r, target_N, fac)

    sylow_info = {}
    for q, E_tot in sorted(fac.items()):
        cof = target_N // (q ** E_tot)
        pts_q = []
        for x_try in range(1, 5000):
            y_try = tonelli_shanks_fp((pow(x_try, 3, r) + b) % r, r)
            if y_try is None or y_try == 0:
                continue
            P_q = ec_mul_clear(cof, (x_try, y_try), r)
            if P_q is not None:
                pts_q.append(P_q)
                if len(pts_q) >= 12:
                    break
        best_e1, G1 = 0, None
        for P_q in pts_q:
            e, T = 0, P_q
            while T is not None:
                T = ec_mul_clear(q, T, r)
                e += 1
            if e > best_e1:
                best_e1, G1 = e, P_q
        if best_e1 == E_tot:
            sylow_info[q] = ("cyclic", E_tot, G1, None, None, None)
        else:
            e1 = best_e1
            assert 2 * e1 == E_tot
            if q % 3 == 1:
                lam1 = next(c for c in range(2, q) if (c * c + c + 1) % q == 0)
                mod_cur = q
                for _ in range(e1 - 1):
                    mod_next = mod_cur * q
                    lam1 = (lam1 - (lam1 * lam1 + lam1 + 1) * pow(2 * lam1 + 1, -1, mod_next)) % mod_next
                    mod_cur = mod_next
                lam2 = (-1 - lam1) % (q ** e1)
                E1_gen, E2_gen = None, None
                for P_q in pts_q:
                    v1 = ec_add_clear(cm_phi_clear(P_q, zeta3, r), ec_mul_clear((-lam2) % (q ** e1), P_q, r), r)
                    v2 = ec_add_clear(cm_phi_clear(P_q, zeta3, r), ec_mul_clear((-lam1) % (q ** e1), P_q, r), r)
                    if E1_gen is None and v1 is not None and ec_mul_clear(q ** (e1 - 1), v1, r) is not None:
                        E1_gen = v1
                    if E2_gen is None and v2 is not None and ec_mul_clear(q ** (e1 - 1), v2, r) is not None:
                        E2_gen = v2
                    if E1_gen is not None and E2_gen is not None:
                        break
                assert E1_gen is not None and E2_gen is not None
                sylow_info[q] = ("cm_split", e1, E1_gen, E2_gen, lam1, lam2)
            elif q <= 11:
                G1_top = ec_mul_clear(q ** (e1 - 1), G1, r)
                span = set()
                cur = None
                for _ in range(q):
                    span.add(cur)
                    cur = ec_add_clear(cur, G1_top, r)
                G2 = next(P_q for P_q in pts_q if (T := ec_mul_clear(q ** (e1 - 1), P_q, r)) is not None and T not in span)
                sylow_info[q] = ("rank2_small", e1, G1, G2, None, None)
            else:
                G1_top = ec_mul_clear(q ** (e1 - 1), G1, r)
                S_shift = None
                for x_s in range(1000, 3000):
                    y_s = tonelli_shanks_fp((pow(x_s, 3, r) + b) % r, r)
                    if y_s is not None and y_s != 0 and ec_mul_clear(q, (x_s, y_s), r) is not None:
                        S_shift = (x_s, y_s)
                        break
                assert S_shift is not None
                G2, zeta_q = None, 1
                for P_q in pts_q:
                    T = ec_mul_clear(q ** (e1 - 1), P_q, r)
                    if T is None or T[0] == G1_top[0]:
                        continue
                    zq = weil_pairing_clear(G1_top, T, S_shift, q, r)
                    if zq != 1:
                        G2, zeta_q = P_q, zq
                        break
                assert G2 is not None
                sylow_info[q] = ("weil_split", e1, G1, G2, S_shift, zeta_q)

    target_elem = grp.get_target()
    delta = 0
    while True:
        x_imp = F.add_const(target_elem, delta)
        y_imp = F.sqrt(F.add_const(F.mul(F.sq(x_imp), x_imp), b))
        if y_imp is not None and not F.is_zero(y_imp):
            Q_imp_jac = (x_imp, y_imp, F.one)
            break
        delta += 1

    Q_rec_clear = None
    for q, E_tot in sorted(fac.items()):
        cof = target_N // (q ** E_tot)
        c_q = pow(cof, -1, q ** E_tot)
        Q_q_jac = jac_mul(cof, Q_imp_jac, F)
        kind, e1, G1, G2, lam1, lam2 = sylow_info[q]

        if kind == "cyclic":
            a, P_base = 0, ec_mul_clear(q ** (e1 - 1), G1, r)
            for k in range(e1):
                sh = ec_mul_clear(a, G1, r)
                Q_rem = jac_add_mixed_clear(Q_q_jac, None if sh is None else (sh[0], (-sh[1]) % r), F)
                a += solve_prime_dlog_in_exponent(jac_mul(q ** (e1 - 1 - k), Q_rem, F), P_base, q, F) * (q ** k)
            comp = ec_mul_clear(a, G1, r)
        elif kind == "cm_split":
            mod_q = q ** e1
            inv_diff = pow((lam1 - lam2) % mod_q, -1, mod_q)
            phi_Q = cm_phi_jac(Q_q_jac, zeta3, F)
            Q_e1 = jac_add(phi_Q, jac_mul((-lam2) % mod_q, Q_q_jac, F), F)
            Q_e2 = jac_add(phi_Q, jac_mul((-lam1) % mod_q, Q_q_jac, F), F)
            a_sc, P1_b = 0, ec_mul_clear(q ** (e1 - 1), G1, r)
            for k in range(e1):
                sh = ec_mul_clear(a_sc, G1, r)
                Q_rem = jac_add_mixed_clear(Q_e1, None if sh is None else (sh[0], (-sh[1]) % r), F)
                a_sc += solve_prime_dlog_in_exponent(jac_mul(q ** (e1 - 1 - k), Q_rem, F), P1_b, q, F) * (q ** k)
            b_sc, P2_b = 0, ec_mul_clear(q ** (e1 - 1), G2, r)
            for k in range(e1):
                sh = ec_mul_clear(b_sc, G2, r)
                Q_rem = jac_add_mixed_clear(Q_e2, None if sh is None else (sh[0], (-sh[1]) % r), F)
                b_sc += solve_prime_dlog_in_exponent(jac_mul(q ** (e1 - 1 - k), Q_rem, F), P2_b, q, F) * (q ** k)
            comp = ec_add_clear(ec_mul_clear((a_sc * inv_diff) % mod_q, G1, r),
                                ec_mul_clear((b_sc * (-inv_diff)) % mod_q, G2, r), r)
        elif kind == "weil_split":
            S_shift, zeta_q = lam1, lam2
            P1_b, P2_b = ec_mul_clear(q ** (e1 - 1), G1, r), ec_mul_clear(q ** (e1 - 1), G2, r)
            inv_zeta = pow(zeta_q, -1, r)
            a, b_coef = 0, 0
            for k in range(e1):
                sh = ec_add_clear(ec_mul_clear(a, G1, r), ec_mul_clear(b_coef, G2, r), r)
                Q_rem = jac_add_mixed_clear(Q_q_jac, None if sh is None else (sh[0], (-sh[1]) % r), F)
                Q_aff = jac_to_affine(jac_mul(q ** (e1 - 1 - k), Q_rem, F), F)
                if Q_aff is None:
                    d1, d2 = 0, 0
                else:
                    d1 = solve_fq_star_dlog_zero_cdh_bsgs(weil_pairing_implicit(Q_aff, P2_b, S_shift, q, F), zeta_q, q, F)
                    d2 = solve_fq_star_dlog_zero_cdh_bsgs(weil_pairing_implicit(Q_aff, P1_b, S_shift, q, F), inv_zeta, q, F)
                a += d1 * (q ** k)
                b_coef += d2 * (q ** k)
            comp = ec_add_clear(ec_mul_clear(a, G1, r), ec_mul_clear(b_coef, G2, r), r)
        else:
            P1_b, P2_b = ec_mul_clear(q ** (e1 - 1), G1, r), ec_mul_clear(q ** (e1 - 1), G2, r)
            tab2 = {}
            for i1 in range(q):
                t1 = ec_mul_clear(i1, P1_b, r)
                for i2 in range(q):
                    pt = ec_add_clear(t1, ec_mul_clear(i2, P2_b, r), r)
                    tab2[None if pt is None else (pow(g, pt[0], P_grp), pow(g, pt[1], P_grp))] = (i1, i2)
            a, b_coef = 0, 0
            for k in range(e1):
                sh = ec_add_clear(ec_mul_clear(a, G1, r), ec_mul_clear(b_coef, G2, r), r)
                Q_rem = jac_add_mixed_clear(Q_q_jac, None if sh is None else (sh[0], (-sh[1]) % r), F)
                Q_aff = jac_to_affine(jac_mul(q ** (e1 - 1 - k), Q_rem, F), F)
                d1, d2 = tab2[None if Q_aff is None else (Q_aff[0].val, Q_aff[1].val)]
                a += d1 * (q ** k)
                b_coef += d2 * (q ** k)
            comp = ec_add_clear(ec_mul_clear(a, G1, r), ec_mul_clear(b_coef, G2, r), r)

        Q_rec_clear = ec_add_clear(Q_rec_clear, ec_mul_clear(c_q, comp, r), r)

    assert Q_rec_clear is not None
    x_rec = (Q_rec_clear[0] - delta) % r
    ok = grp.verify_solution(x_rec)
    assert ok
    dt = time.time() - t0
    or_s = f"sqdh={grp.sqdh_calls:,}" if square_only else f"cdh={grp.cdh_calls:,}"
    print(f"  [PASS] {label:44s} | r={r.bit_length():3d}b | b={b:2d}, d={delta} | {or_s:16s} | eq={grp.eq_calls:7,d} | {dt:5.2f}s | g^x==T: {ok}")


def main():
    print("=" * 112)
    print("NULL-CONE LEMMA AND BLIND DLP-TO-CDH RECOVERIES ON BLS12, BN, AND 255-BIT BLS12-381")
    print("=" * 112)
    verify_null_cone_lemma()

    u1 = 10
    r1 = u1**4 - u1**2 + 1
    solve_blind_j0("BLS12(u=10) j=0 #E=u^4", r1, u1**4, {2: 4, 5: 4}, seed=101)
    solve_blind_j0("BLS12(u=10) squaring oracle (polarization)", r1, u1**4, {2: 4, 5: 4}, seed=101, square_only=True)
    u2 = 4
    r2 = 36*u2**4 + 36*u2**3 + 18*u2**2 + 6*u2 + 1
    solve_blind_j0("BN(u=4) j=0 #E=12*u^2*(3u^2+3u+1)", r2, 12*u2**2*(3*u2**2+3*u2+1), {2: 6, 3: 1, 61: 1}, seed=201)
    u3 = 2**16
    r3 = u3**4 - u3**2 + 1
    solve_blind_j0("BLS12(u=2^16) 64b #E=u^4=2^64", r3, u3**4, {2: 64}, seed=301)

    # 255-bit BLS12-381
    u_381 = -0xd201000000010000
    r_381 = u_381**4 - u_381**2 + 1
    assert r_381 == 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
    fac_pm1 = {3: 2, 11: 2, 19: 2, 10177: 2, 125527: 2, 859267: 2, 2508409: 2, 2529403: 2, 52437899: 2}
    fac_u4 = {2: 64, 906349: 4, 254760293: 4}
    solve_blind_j0("BLS12-381 (255b) E_2: #E=(u-1)^2(u+1)^2", r_381, (u_381-1)**2*(u_381+1)**2, fac_pm1, seed=20261226)
    solve_blind_j0("BLS12-381 (255b) E_5: #E=u^4 (CM + Weil)", r_381, u_381**4, fac_u4, seed=20261227)
    print("\nAll BLS12-381, BN, squaring-oracle, and null-cone verifications passed (exit 0).")


if __name__ == "__main__":
    main()
