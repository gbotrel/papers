#!/usr/bin/env python3
"""
verify_pure_fq_cdh_and_bt_sharing.py
====================================
Standalone, Zero-Complex, Zero-Float, Pure-Characteristic-p Reproducibility Suite
for Subgroup-CDH in Arbitrary Odd-Characteristic F_q^* & Balanced-Ternary Formal Theta Sharing.

Certifies (stdlib Python 3 only, PYTHONDONTWRITEBYTECODE=1):
  PART 1: Unconditional Gauss-Hankel-Circulant Full Rank Theorem over F_q:
          G_r * G_r^{(-)} == r != 0 (mod p) => G_r != 0 unconditionally => rank_{F_q}(M) == r,
          verifying exact S_tilde_mu(s) = zeta^{-s^2} * (M * mu)_s across 4 authentic curves
          (BN_u1, BLS12_u4, BN_u-2, BLS12_u-5) + 20 additional odd-prime (r, q) pairs.
  PART 2: Live Blind t=2 (Unaveraged Zero-Dilation vs 1-Var Diamond) & t=3 (4-var bivariate)
          Pure-F_q Formal-Theta 3-Call Subgroup-CDH Solves (zeta, g^a, g^b) |-> g^{ab} with zero
          secret access and Q_0-Subtree Sharing Telemetry across BN_u1 (r=97), BLS12_u4 (r=241),
          BN_u-2 (r=349), BLS12_u-5 (r=601), Multivariate Lambda in mu_r^d Q_0 Non-Vanishing
          Certification, and Parallelogram Separation-Rank Theorem (rank == |V| on boxes, > |V| on balls).
  PART 3: 11/11 Live Bit-Exact Balanced-Ternary Riemann Subset-Convolution Leaf Sharing
          (L = 3^r -> R = 2^r = L^{log_3 2} = L^{0.630930}, up to L=81 -> R=16, 5.06x collapse):
            (a) 5/5 Pure-F_q untwisted quadratic-phase BT-Subset-Conv (BN_u1 & BLS12_u4),
            (b) 6/6 Pure-F_p elliptic-curve alternating 2-isogeny BT-Riemann with unit weights 1
                (self-contained level-2 Mumford theta model on BN_u1 & BLS12_u4),
            (c) Exact m=13 Phase-Weighted Triplet Closure (L=27 -> R=16, L^{(4/3)log_3 2}),
                Tightened Arbitrary-Weight Closure |B| <= 3 * L^{1/(2 - log_3 2)},
                and Column-Sum Obstruction checks on M_3, M_5, and M_9.
"""

import math
import random
import sys
import time
from typing import Dict, List, Optional, Tuple

sys.dont_write_bytecode = True


def sep(title: str) -> None:
    print(f"\n{'=' * 112}\n{title}\n{'=' * 112}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def prim_r_root(r: int, q: int) -> int:
    assert (q - 1) % r == 0
    e = (q - 1) // r
    return next(pow(g, e, q) for g in range(2, q) if pow(g, e, q) != 1)


# =============================================================================
# PART 1: UNCONDITIONAL GAUSS-HANKEL-CIRCULANT FULL RANK OVER F_q
# =============================================================================

def part1_unconditional_gauss_circulant() -> None:
    sep("PART 1: UNCONDITIONAL GAUSS-HANKEL-CIRCULANT FULL RANK THEOREM (G_r * G_r^{(-)} == r != 0 mod p)")
    curves = [
        ("BN_u1",     97,  389,  41),
        ("BLS12_u4", 241, 1447, 113),
        ("BN_u-2",   349, 3491, 173),
        ("BLS12_u-5",601, 3607, 277),
    ]
    for tag, r, q, s_sec in curves:
        zeta = prim_r_root(r, q)
        G_r = sum(pow(zeta, (u * u) % r, q) for u in range(r)) % q
        G_r_neg = sum(pow(zeta, (-u * u) % r, q) for u in range(r)) % q
        assert (G_r * G_r_neg) % q == r % q and (r % q) != 0 and G_r != 0
        # Verify exact eigenvalue formula Lambda_k = G_r * zeta^{-(k/2)^2 mod r} for circulant C_{s,v} = zeta^{(v-s)^2}
        inv2 = (r + 1) // 2
        max_diff = 0
        for k in range(0, r, max(1, r // 25)):
            lam_dir = sum(pow(zeta, (u * u + k * u) % r, q) for u in range(r)) % q
            t = (k * inv2) % r
            lam_id = (G_r * pow(zeta, (-t * t) % r, q)) % q
            max_diff = max(max_diff, (lam_dir - lam_id) % q)
        assert max_diff == 0
        # Verify exact extraction identity: S_tilde_mu(s) = sum_v mu(v) zeta^{v^2 + 2vs} == zeta^{-s^2} * (M mu)_s
        # For mu(v) == c0 constant: (M mu)_s == c0 * G_r (constant in s), S_tilde_mu(s) == c0 * G_r * zeta^{-s^2}!
        c0 = 7
        S_tilde = sum((c0 * pow(zeta, (v * v + 2 * v * s_sec) % r, q)) % q for v in range(r)) % q
        M_mu_s = sum((c0 * pow(zeta, ((v + s_sec) * (v + s_sec)) % r, q)) % q for v in range(r)) % q
        assert M_mu_s == (c0 * G_r) % q
        assert S_tilde == (pow(zeta, (-s_sec * s_sec) % r, q) * M_mu_s) % q
        print(
            f"  [PASS GAUSS] {tag:<9} r={r:3d}, F_{q:<4} | G_r={G_r:4d}, G_r^{{(-)}}=\x20{G_r_neg:4d}, "
            f"G_r*G_r^{{(-)}}=\x20{(G_r*G_r_neg)%q:3d} == r | rank=r/{r} | S_tilde == zeta^{{-s^2}}(M*mu) EXACT!"
        )

    # Extended check across 20 odd primes r
    extra_r = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
    for r in extra_r:
        q = 2 * r + 1
        while not is_prime(q):
            q += 2 * r
        z = prim_r_root(r, q)
        gr = sum(pow(z, (u * u) % r, q) for u in range(r)) % q
        grn = sum(pow(z, (-u * u) % r, q) for u in range(r)) % q
        assert (gr * grn) % q == r % q and gr != 0
    print(f"  [PASS SCAN ] 20/20 additional odd-prime (r, q) pairs satisfy G_r * G_r^{{(-)}} == r != 0 (mod q) (0 exceptions)!")


# =============================================================================
# PART 2: PURE-F_q FORMAL-THETA BLIND CDH (t=2 UNAVG vs DIAM & t=3 BIVARIATE)
# =============================================================================

def fp_poly_mul(a: List[int], b: List[int], deg: int, p: int) -> List[int]:
    la, lb = min(len(a), deg + 1), min(len(b), deg + 1)
    max_c = min(la, lb) * (p - 1) * (p - 1)
    nbytes = max(2, (max_c.bit_length() + 9) // 8)
    ba = bytearray(la * nbytes)
    for i in range(la):
        if a[i]:
            ba[i * nbytes : (i + 1) * nbytes] = a[i].to_bytes(nbytes, "little")
    pa = int.from_bytes(ba, "little")
    if pa == 0:
        return [0] * (deg + 1)
    bb = bytearray(lb * nbytes)
    for i in range(lb):
        if b[i]:
            bb[i * nbytes : (i + 1) * nbytes] = b[i].to_bytes(nbytes, "little")
    pb = int.from_bytes(bb, "little")
    if pb == 0:
        return [0] * (deg + 1)
    prod = pa * pb
    pbytes = prod.to_bytes(max((deg + 1) * nbytes, (prod.bit_length() + 7) // 8), "little")
    fb = int.from_bytes
    return [fb(pbytes[i * nbytes : (i + 1) * nbytes], "little") % p for i in range(deg + 1)]


def fp_poly_sqrt_newton(sq: List[int], l0: int, lead: int, deg: int, p: int) -> List[int]:
    if l0 > deg:
        return [0] * (deg + 1)
    d_rem = deg - l0
    H = [sq[2 * l0 + k] if (2 * l0 + k < len(sq)) else 0 for k in range(d_rem + 1)]
    assert (lead * lead) % p == H[0] and (lead % p) != 0
    inv2 = (p + 1) // 2
    u = [lead % p]
    inv_u = [pow(lead % p, -1, p)]
    cur = 0
    while cur < d_rem:
        nxt = min(d_rem, 2 * cur + 1)
        u_pad = u + [0] * (nxt - cur)
        inv_pad = inv_u + [0] * (nxt - cur)
        u_sq = fp_poly_mul(u_pad, u_pad, nxt, p)
        diff = [(H[i] - u_sq[i]) % p for i in range(nxt + 1)]
        corr = fp_poly_mul(diff, inv_pad, nxt, p)
        u_new = [(u_pad[i] + corr[i] * inv2) % p for i in range(nxt + 1)]
        ui = fp_poly_mul(u_new, inv_pad, nxt, p)
        two_m = [((2 if i == 0 else 0) - ui[i]) % p for i in range(nxt + 1)]
        inv_new = fp_poly_mul(inv_pad, two_m, nxt, p)
        u, inv_u, cur = u_new, inv_new, nxt
    return [0] * l0 + u[: d_rem + 1]


def fwht_fp_polys(arr: List[List[int]], deg: int, p: int) -> List[List[int]]:
    n = len(arr)
    out = [list(poly[: deg + 1]) + [0] * max(0, deg + 1 - len(poly)) for poly in arr]
    bit = 1
    while bit < n:
        for i in range(0, n, 2 * bit):
            for j in range(i, i + bit):
                u, v = out[j], out[j + bit]
                out[j] = [(u[k] + v[k]) % p for k in range(deg + 1)]
                out[j + bit] = [(u[k] - v[k]) % p for k in range(deg + 1)]
        bit <<= 1
    return out


class SharedQ0FormalThetaEngine:
    """
    Pure-F_q formal-theta leaf evaluator using ONLY public subgroup elements in mu_r <= F_q^*.
    Zero discrete logarithms or secret exponents are ever passed to this engine.
    """
    def __init__(self, r: int, w: List[int], alpha_r: int, zeta: int, qf: int, K: int):
        self.r, self.w, self.d = r, list(w), len(w)
        self.n_cosets = 1 << self.d
        self.alpha_r, self.zeta, self.qf, self.K = alpha_r % r, zeta, qf, K
        self.inv_nc = pow(self.n_cosets, -1, qf)
        self.K_p, self.K_q = [K, K // 2], [0, K]
        while self.K_q[-1] > self.d + 2 or self.K_p[-1] > 2:
            kp_n = self.K_p[-1] // 2
            kq_n = max(self.K_p[-1], (self.K_q[-1] + self.d) // 2)
            if kp_n == self.K_p[-1] and kq_n >= self.K_q[-1]:
                break
            self.K_p.append(kp_n)
            self.K_q.append(kq_n)
        self.J = len(self.K_p) - 1
        self.q0_fwhts = self.q0_sqrts = self.p_fwhts_per_leaf = self.p_sqrts_per_leaf = self.leaf_evals = 0
        self.hat_Q: List[Optional[List[List[int]]]] = [None] * (self.J + 1)
        self._build_q0_tower()

    def _eval_F_quad(self, x: List[int], ell: int, eta: int) -> int:
        u = sum(self.w[i] * x[i] for i in range(self.d)) % self.r
        p2 = pow(2, ell, self.r)
        q_part = pow(self.zeta, (self.alpha_r * p2 * u * u) % self.r, self.qf)
        if eta == 1:
            return q_part
        return (q_part * pow(eta, (p2 * u) % self.r, self.qf)) % self.qf

    def _build_q0_tower(self) -> None:
        kqJ = self.K_q[self.J]
        Q_arr = [[0] * (kqJ + 1) for _ in range(self.n_cosets)]
        cur = [0] * self.d

        def enum_q0(idx, rem, mask, val):
            if idx == self.d:
                Q_arr[mask][val] = (Q_arr[mask][val] + self._eval_F_quad(cur, self.J, 1)) % self.qf
                return
            rad = math.isqrt(rem)
            for x in range(-rad, rad + 1):
                cur[idx] = x
                enum_q0(idx + 1, rem - x * x, mask | ((x & 1) << idx), val + x * x)

        enum_q0(0, kqJ, 0, 0)
        Q_tower = [None] * (self.J + 1)
        Q_tower[self.J] = Q_arr
        for ell in range(self.J - 1, 0, -1):
            kq = self.K_q[ell]
            deg_h = (kq + self.d) // 2
            sq_deg = kq + self.d
            Q_h = [Q_tower[ell + 1][c][: deg_h + 1] for c in range(self.n_cosets)]
            hq = fwht_fp_polys(Q_h, deg_h, self.qf)
            self.q0_fwhts += 1
            hc = [fp_poly_mul(hq[i], hq[i], deg_h, self.qf) for i in range(self.n_cosets)]
            cc_raw = fwht_fp_polys(hc, deg_h, self.qf)
            self.q0_fwhts += 1
            cc = [[(c * self.inv_nc) % self.qf for c in poly] for poly in cc_raw]
            new_Q = []
            for b in range(self.n_cosets):
                sq_b = [0] * (sq_deg + 1)
                for i, v in enumerate(cc[b]):
                    if 2 * i <= sq_deg:
                        sq_b[2 * i] = v
                ones = [pos for pos in range(self.d) if (b >> pos) & 1]
                l0 = len(ones)
                lead = 0
                for sm in range(1 << l0):
                    xv = [0] * self.d
                    for io, pos in enumerate(ones):
                        xv[pos] = 1 if ((sm >> io) & 1) else -1
                    lead = (lead + self._eval_F_quad(xv, ell, 1)) % self.qf
                self.q0_sqrts += 1
                new_Q.append(fp_poly_sqrt_newton(sq_b, l0, lead, kq, self.qf))
            Q_tower[ell] = new_Q
        for ell in range(self.J):
            kp = self.K_p[ell]
            Q_tr = [Q_tower[ell + 1][c][: kp + 1] for c in range(self.n_cosets)]
            self.hat_Q[ell + 1] = fwht_fp_polys(Q_tr, kp, self.qf)
            self.q0_fwhts += 1

    def eval_leaf(self, eta: int) -> List[List[int]]:
        self.leaf_evals += 1
        kpJ = self.K_p[self.J]
        P_arr = [[0] * (kpJ + 1) for _ in range(self.n_cosets)]
        cur = [0] * self.d

        def enum_ptri(idx, rem, mask, val):
            if idx == self.d:
                P_arr[mask][val] = (P_arr[mask][val] + self._eval_F_quad(cur, self.J, eta)) % self.qf
                return
            rad = math.isqrt(8 * rem + 1)
            for x in range((1 - rad + 1) // 2, (1 + rad) // 2 + 1):
                c = x * (x - 1) // 2
                if c <= rem:
                    cur[idx] = x
                    enum_ptri(idx + 1, rem - c, mask | ((x & 1) << idx), val + c)

        enum_ptri(0, kpJ, 0, 0)
        lf = ls = 0
        for ell in range(self.J - 1, -1, -1):
            kp = self.K_p[ell]
            P_st = [[0] * (kp + 1) for _ in range(self.n_cosets)]
            for c in range(self.n_cosets):
                for i, v in enumerate(P_arr[c]):
                    if 2 * i <= kp:
                        P_st[c][2 * i] = v
            hp = fwht_fp_polys(P_st, kp, self.qf)
            lf += 1
            hq = self.hat_Q[ell + 1]
            hc = [fp_poly_mul(hp[i], hq[i], kp, self.qf) for i in range(self.n_cosets)]
            conv_raw = fwht_fp_polys(hc, kp, self.qf)
            lf += 1
            conv_p = [[(c * self.inv_nc) % self.qf for c in poly] for poly in conv_raw]
            new_P = []
            for a in range(self.n_cosets):
                xa = [(a >> i) & 1 for i in range(self.d)]
                lead = self._eval_F_quad(xa, ell, eta)
                ls += 1
                new_P.append(fp_poly_sqrt_newton(conv_p[a], 0, lead, kp, self.qf))
            P_arr = new_P
        self.p_fwhts_per_leaf, self.p_sqrts_per_leaf = lf, ls
        return P_arr


def solve_rref_min_K(cols: List[List[int]], p: int) -> Tuple[int, List[int]]:
    R = len(cols[0])
    basis, basis_order = {}, []
    for K, col in enumerate(cols):
        v = [x % p for x in col]
        comb = {K: 1}
        for pr in basis_order:
            bvec, bcomb = basis[pr]
            f = v[pr]
            if f:
                v = [(v[i] - f * bvec[i]) % p for i in range(R)]
                for ki, val in bcomb.items():
                    comb[ki] = (comb.get(ki, 0) - f * val) % p
        pr = next((i for i in range(R) if v[i] != 0), None)
        if pr is not None:
            invp = pow(v[pr], -1, p)
            basis[pr] = ([(x * invp) % p for x in v], {ki: (val * invp) % p for ki, val in comb.items() if val % p != 0})
            basis_order.append(pr)
        t = [1] * R
        sol = {}
        for pr in basis_order:
            bvec, bcomb = basis[pr]
            f = t[pr]
            if f:
                t = [(t[i] - f * bvec[i]) % p for i in range(R)]
                for ki, val in bcomb.items():
                    sol[ki] = (sol.get(ki, 0) + f * val) % p
        if all(x == 0 for x in t):
            return K, [sol.get(k, 0) % p for k in range(K + 1)]
    raise RuntimeError("No radial kernel found")


def build_ptri_kernel_2d(Y: int, qf: int, diamond: bool) -> Tuple[int, List[int], Dict[Tuple[int, int], int], int]:
    Kmax = Y * Y + 2 * Y + 12 if not diamond else (Y * Y) // 2 + 8
    rad = math.isqrt(8 * Kmax + 1)
    lo, hi = (1 - rad) // 2 - 1, (1 + rad) // 2 + 1
    raw = [[[0] * Y for _ in range(Y)] for _ in range(Kmax + 1)]
    for x0 in range(lo, hi + 1):
        t0 = x0 * (x0 - 1) // 2
        if t0 > Kmax:
            continue
        for x1 in range(lo, hi + 1):
            t1 = x1 * (x1 - 1) // 2
            if t0 + t1 <= Kmax:
                raw[t0 + t1][x0 % Y][x1 % Y] += 1
    half_Y = (Y - 1) // 2 if diamond else 1
    cols = []
    for k in range(Kmax + 1):
        col = []
        for u0 in range(Y):
            for u1 in range(Y):
                v = sum(raw[k][(a * u0) % Y][(a * u1) % Y] for a in range(1, half_Y + 1)) if diamond else raw[k][u0][u1]
                col.append(v)
        cols.append(col)
    K_min, weights = solve_rref_min_K(cols, qf)
    rad_k = math.isqrt(8 * K_min + 1)
    lo_k, hi_k = (1 - rad_k) // 2 - 1, (1 + rad_k) // 2 + 1
    ker: Dict[Tuple[int, int], int] = {}
    max_r = 0
    for x0 in range(lo_k, hi_k + 1):
        t0 = x0 * (x0 - 1) // 2
        if t0 > K_min:
            continue
        for x1 in range(lo_k, hi_k + 1):
            t1 = x1 * (x1 - 1) // 2
            k = t0 + t1
            if k <= K_min and weights[k]:
                for a in (range(1, half_Y + 1) if diamond else (1,)):
                    pt = (a * x0, a * x1)
                    ker[pt] = (ker.get(pt, 0) + weights[k]) % qf
                    max_r = max(max_r, abs(pt[0]), abs(pt[1]))
    coset_sum = [[0] * Y for _ in range(Y)]
    for (dx, dy), wt in ker.items():
        coset_sum[dx % Y][dy % Y] = (coset_sum[dx % Y][dy % Y] + wt) % qf
    assert all(coset_sum[u0][u1] == 1 for u0 in range(Y) for u1 in range(Y))
    return K_min, weights, ker, max_r


def solve_blind_t2_cdh(
    r: int, qf: int, zeta: int, ga: int, gb: int, Y: int, M1: int, M2: int, diamond: bool
) -> Tuple[int, int, int, int, int]:
    """
    Genuinely blind pure-F_q t=2 Subgroup-CDH solver:
      Input:  (r, qf, zeta, ga = zeta^a, gb = zeta^b) + public tiling config (Y, M1, M2, diamond)
      Output: (gab = zeta^{ab}, K_min, R_z, shared_fwhts, unshared_fwhts)
    Zero access to secrets (a, b) anywhere inside this function.
    """
    B0, B1 = Y * M1, Y * M2
    K_min, weights, ker, R_z = build_ptri_kernel_2d(Y, qf, diamond=diamond)
    w_box = [1, B0]
    half_Y = (Y - 1) // 2 if diamond else 1
    engines = [SharedQ0FormalThetaEngine(r, [(a * w_box[0]) % r, (a * w_box[1]) % r], 1, zeta, qf, K_min) for a in range(1, half_Y + 1)]
    cov: Dict[Tuple[int, int], int] = {}
    for m0 in range(M1):
        for m1 in range(M2):
            ox, oy = Y * m0, Y * m1
            for (dx, dy), wt in ker.items():
                if wt:
                    cov[(ox + dx, oy + dy)] = (cov.get((ox + dx, oy + dy), 0) + wt) % qf
    bdy = []
    for (x0, x1), wt in cov.items():
        in_t = 0 <= x0 < B0 and 0 <= x1 < B1 and (x0 + B0 * x1) < r
        diff = (wt - (1 if in_t else 0)) % qf
        if diff:
            bdy.append(((x0 + B0 * x1) % r, diff))
    for x0 in range(B0):
        for x1 in range(B1):
            if x0 + B0 * x1 < r and (x0, x1) not in cov:
                bdy.append(((x0 + B0 * x1) % r, qf - 1))

    def eval_S_from_group_elem(h_elem: int) -> int:
        """Evaluate S_tilde_1(h) = sum_{v in Z/rZ} zeta^{v^2} h^{2v} using ONLY group ops on (zeta, h_elem)."""
        h2 = (h_elem * h_elem) % qf
        tot = 0
        for m0 in range(M1):
            for m1 in range(M2):
                su = (Y * m0 + B0 * Y * m1) % r
                pc = (pow(zeta, (su * su) % r, qf) * pow(h2, su, qf)) % qf
                eta = (pow(zeta, (2 * su) % r, qf) * h2) % qf
                for eng in engines:
                    P_arr = eng.eval_leaf(eta)
                    sa = sum((weights[k] * sum(P_arr[c][k] for c in range(4))) % qf for k in range(K_min + 1) if weights[k]) % qf
                    tot = (tot + pc * sa) % qf
        for u, diff in bdy:
            term = (pow(zeta, (u * u) % r, qf) * pow(h2, u, qf)) % qf
            tot = (tot - diff * term) % qf
        return tot

    S_one = eval_S_from_group_elem(1)
    S_ga = eval_S_from_group_elem(ga)
    S_gb = eval_S_from_group_elem(gb)
    S_gab_in = eval_S_from_group_elem((ga * gb) % qf)
    sh_f = sum(e.q0_fwhts + e.leaf_evals * e.p_fwhts_per_leaf for e in engines)
    un_f = sum(e.leaf_evals * (e.q0_fwhts + e.p_fwhts_per_leaf) for e in engines)

    # Blind Square-DH: SqDH(h) = S_tilde_1(1) * S_tilde_1(h)^{-1} = G_r * (G_r * zeta^{-s^2})^{-1} = zeta^{s^2}
    sq_a = (S_one * pow(S_ga, -1, qf)) % qf
    sq_b = (S_one * pow(S_gb, -1, qf)) % qf
    sq_ab = (S_one * pow(S_gab_in, -1, qf)) % qf
    gab = pow((sq_ab * pow((sq_a * sq_b) % qf, -1, qf)) % qf, (r + 1) // 2, qf)
    return gab, K_min, R_z, sh_f, un_f


def run_live_t2_cdh(tag: str, r: int, qf: int, Y: int, M1: int, M2: int, a_sec: int, b_sec: int, diamond: bool) -> None:
    t0 = time.perf_counter()
    zeta = prim_r_root(r, qf)
    ga = pow(zeta, a_sec, qf)
    gb = pow(zeta, b_sec, qf)
    gab, K_min, R_z, sh_f, un_f = solve_blind_t2_cdh(r, qf, zeta, ga, gb, Y, M1, M2, diamond=diamond)
    assert gab == pow(zeta, (a_sec * b_sec) % r, qf), f"Blind t=2 CDH mismatch on {tag}"
    B0, B1 = Y * M1, Y * M2
    mode = "DIAM " if diamond else "UNAVG"
    print(
        f"  [PASS t=2 {mode}] {tag:<9} r={r:3d} F_{qf:<4} | Y={Y}, box={B0:2d}x{B1:2d}, K={K_min:2d}, R_z={R_z:2d} | "
        f"CDH FWHTs: {sh_f:4d}/{un_f:4d} ({un_f/sh_f:.2f}x) | blind g^(ab) EXACT ({time.perf_counter()-t0:.3f}s)"
    )


def fp_matrix_rank(M: List[List[int]], p: int) -> int:
    A = [list(row) for row in M]
    nr, nc = len(A), len(A[0])
    rk, r0 = 0, 0
    for c in range(nc):
        piv = next((rr for rr in range(r0, nr) if A[rr][c] % p != 0), None)
        if piv is None:
            continue
        A[r0], A[piv] = A[piv], A[r0]
        inv = pow(A[r0][c], -1, p)
        A[r0] = [(x * inv) % p for x in A[r0]]
        for rr in range(r0 + 1, nr):
            f = A[rr][c]
            if f:
                A[rr] = [(A[rr][j] - f * A[r0][j]) % p for j in range(nc)]
        rk += 1
        r0 += 1
        if r0 == nr:
            break
    return rk


def solve_blind_t3_cdh(
    r: int, qf: int, zeta: int, ga: int, gb: int, a0: int, a1: int, M1: int, M2: int
) -> Tuple[int, int, int]:
    """
    Genuinely blind pure-F_q t=3 (4-variable bivariate) Subgroup-CDH solver:
      Input:  (r, qf, zeta, ga = zeta^a, gb = zeta^b) + public schedule (a0, a1, M1, M2)
      Output: (gab = zeta^{ab}, K0, K1)
    Zero access to secrets (a, b) anywhere inside this function.
    """
    Y_tot = a0 * a1
    B0, B1 = Y_tot * M1, Y_tot * M2
    K0, w0_k, ker0, _ = build_ptri_kernel_2d(a0, qf, diamond=False)
    K1, w1_k, ker1, _ = build_ptri_kernel_2d(a1, qf, diamond=False)
    mu: Dict[Tuple[int, int], int] = {}
    for (x0, y0), c0 in ker0.items():
        if c0:
            for (x1, y1), c1 in ker1.items():
                if c1:
                    pt = (x0 + a0 * x1, y0 + a0 * y1)
                    mu[pt] = (mu.get(pt, 0) + c0 * c1) % qf
    w4 = [1, B0, a0 % r, (a0 * B0) % r]
    nc = 16
    inv16 = pow(16, -1, qf)

    def bmul(A, B, d1, d2):
        st = 2 * d2 + 1
        pa, pb = [0] * ((d1 + 1) * st), [0] * ((d1 + 1) * st)
        for i in range(d1 + 1):
            for j in range(d2 + 1):
                pa[i * st + j], pb[i * st + j] = A[i][j], B[i][j]
        pr = fp_poly_mul(pa, pb, d1 * st + d2, qf)
        return [[pr[i * st + j] for j in range(d2 + 1)] for i in range(d1 + 1)]

    def bsqrt(sq, lead, d1, d2):
        inv2 = (qf + 1) // 2
        assert (lead * lead) % qf == sq[0][0]
        u = [[0] * (d2 + 1) for _ in range(d1 + 1)]
        iu = [[0] * (d2 + 1) for _ in range(d1 + 1)]
        u[0][0], iu[0][0] = lead % qf, pow(lead % qf, -1, qf)
        ct = 0
        while ct < d1 + d2:
            nxt = min(d1 + d2, 2 * ct + 1)
            n1, n2 = min(d1, nxt), min(d2, nxt)
            us = [row[: n2 + 1] for row in u[: n1 + 1]]
            ivs = [row[: n2 + 1] for row in iu[: n1 + 1]]
            u2 = bmul(us, us, n1, n2)
            df = [[(sq[i][j] - u2[i][j]) % qf for j in range(n2 + 1)] for i in range(n1 + 1)]
            cr = bmul(df, ivs, n1, n2)
            un = [[(us[i][j] + cr[i][j] * inv2) % qf for j in range(n2 + 1)] for i in range(n1 + 1)]
            ui = bmul(un, ivs, n1, n2)
            tm = [[((2 if i == 0 and j == 0 else 0) - ui[i][j]) % qf for j in range(n2 + 1)] for i in range(n1 + 1)]
            ivn = bmul(ivs, tm, n1, n2)
            for i in range(n1 + 1):
                for j in range(n2 + 1):
                    u[i][j], iu[i][j] = un[i][j], ivn[i][j]
            ct = nxt
        return u

    def bfwht(arr, d1, d2):
        out = [[[arr[m][i][j] for j in range(d2 + 1)] for i in range(d1 + 1)] for m in range(nc)]
        bit = 1
        while bit < nc:
            for i in range(0, nc, 2 * bit):
                for j in range(i, i + bit):
                    A, B = out[j], out[j + bit]
                    out[j] = [[(A[x][y] + B[x][y]) % qf for y in range(d2 + 1)] for x in range(d1 + 1)]
                    out[j + bit] = [[(A[x][y] - B[x][y]) % qf for y in range(d2 + 1)] for x in range(d1 + 1)]
            bit <<= 1
        return out

    def ef4_group(vec, ell, eta: int) -> int:
        u = (w4[0] * vec[0] + w4[1] * vec[1] + w4[2] * vec[2] + w4[3] * vec[3]) % r
        p2 = pow(2, ell, r)
        q_part = pow(zeta, (p2 * u * u) % r, qf)
        if eta == 1:
            return q_part
        return (q_part * pow(eta, (p2 * u) % r, qf)) % qf

    kp1_0, kp1_1 = K0 // 2, K1 // 2
    Q1 = [[[0] * (K1 + 1) for _ in range(K0 + 1)] for _ in range(nc)]
    r0, r1 = math.isqrt(K0), math.isqrt(K1)
    q0p = [(x0, x1, x0 * x0 + x1 * x1) for x0 in range(-r0, r0 + 1) for x1 in range(-r0, r0 + 1) if x0 * x0 + x1 * x1 <= K0]
    q1p = [(y0, y1, y0 * y0 + y1 * y1) for y0 in range(-r1, r1 + 1) for y1 in range(-r1, r1 + 1) if y0 * y0 + y1 * y1 <= K1]
    for x0, x1, d0 in q0p:
        m0 = (x0 & 1) | ((x1 & 1) << 1)
        for y0, y1, d1 in q1p:
            m = m0 | ((y0 & 1) << 2) | ((y1 & 1) << 3)
            Q1[m][d0][d1] = (Q1[m][d0][d1] + ef4_group((x0, x1, y0, y1), 1, 1)) % qf
    hat_Q1 = bfwht(Q1, K0, K1)

    rp0, rp1 = math.isqrt(8 * kp1_0 + 1), math.isqrt(8 * kp1_1 + 1)
    p0x = [x for x in range((1 - rp0 + 1) // 2, (1 + rp0) // 2 + 1) if x * (x - 1) // 2 <= kp1_0]
    p1x = [x for x in range((1 - rp1 + 1) // 2, (1 + rp1) // 2 + 1) if x * (x - 1) // 2 <= kp1_1]
    p0p = [(x0, x1, x0 * (x0 - 1) // 2 + x1 * (x1 - 1) // 2) for x0 in p0x for x1 in p0x if x0 * (x0 - 1) // 2 + x1 * (x1 - 1) // 2 <= kp1_0]
    p1p = [(y0, y1, y0 * (y0 - 1) // 2 + y1 * (y1 - 1) // 2) for y0 in p1x for y1 in p1x if y0 * (y0 - 1) // 2 + y1 * (y1 - 1) // 2 <= kp1_1]

    def eval_leaf(eta: int) -> int:
        P1 = [[[0] * (kp1_1 + 1) for _ in range(kp1_0 + 1)] for _ in range(nc)]
        for x0, x1, d0 in p0p:
            m0 = (x0 & 1) | ((x1 & 1) << 1)
            for y0, y1, d1 in p1p:
                m = m0 | ((y0 & 1) << 2) | ((y1 & 1) << 3)
                P1[m][d0][d1] = (P1[m][d0][d1] + ef4_group((x0, x1, y0, y1), 1, eta)) % qf
        Pst = [[[0] * (K1 + 1) for _ in range(K0 + 1)] for _ in range(nc)]
        for m in range(nc):
            for i in range(kp1_0 + 1):
                if 2 * i <= K0:
                    for j in range(kp1_1 + 1):
                        if 2 * j <= K1:
                            Pst[m][2 * i][2 * j] = P1[m][i][j]
        hp = bfwht(Pst, K0, K1)
        hc = [bmul(hp[m], hat_Q1[m], K0, K1) for m in range(nc)]
        cr = bfwht(hc, K0, K1)
        tot = 0
        for a in range(nc):
            sq = [[(cr[a][i][j] * inv16) % qf for j in range(K1 + 1)] for i in range(K0 + 1)]
            Pa = bsqrt(sq, ef4_group((a & 1, (a >> 1) & 1, (a >> 2) & 1, (a >> 3) & 1), 0, eta), K0, K1)
            for i in range(K0 + 1):
                if w0_k[i]:
                    for j in range(K1 + 1):
                        if w1_k[j]:
                            tot = (tot + w0_k[i] * w1_k[j] * Pa[i][j]) % qf
        return tot

    cov: Dict[Tuple[int, int], int] = {}
    for m0 in range(M1):
        for m1 in range(M2):
            ox, oy = Y_tot * m0, Y_tot * m1
            for (dx, dy), wt in mu.items():
                if wt:
                    cov[(ox + dx, oy + dy)] = (cov.get((ox + dx, oy + dy), 0) + wt) % qf
    bdy = []
    for (x0, x1), wt in cov.items():
        in_t = 0 <= x0 < B0 and 0 <= x1 < B1 and (x0 + B0 * x1) < r
        df = (wt - (1 if in_t else 0)) % qf
        if df:
            bdy.append(((x0 + B0 * x1) % r, df))
    for x0 in range(B0):
        for x1 in range(B1):
            if x0 + B0 * x1 < r and (x0, x1) not in cov:
                bdy.append(((x0 + B0 * x1) % r, qf - 1))

    def eval_S_from_group_elem(h_elem: int) -> int:
        h2 = (h_elem * h_elem) % qf
        tot = 0
        for m0 in range(M1):
            for m1 in range(M2):
                su = (Y_tot * m0 + B0 * Y_tot * m1) % r
                pc = (pow(zeta, (su * su) % r, qf) * pow(h2, su, qf)) % qf
                eta = (pow(zeta, (2 * su) % r, qf) * h2) % qf
                tot = (tot + pc * eval_leaf(eta)) % qf
        for u, df in bdy:
            term = (pow(zeta, (u * u) % r, qf) * pow(h2, u, qf)) % qf
            tot = (tot - df * term) % qf
        return tot

    S_one = eval_S_from_group_elem(1)
    sq_a = (S_one * pow(eval_S_from_group_elem(ga), -1, qf)) % qf
    sq_b = (S_one * pow(eval_S_from_group_elem(gb), -1, qf)) % qf
    sq_ab = (S_one * pow(eval_S_from_group_elem((ga * gb) % qf), -1, qf)) % qf
    gab = pow((sq_ab * pow((sq_a * sq_b) % qf, -1, qf)) % qf, (r + 1) // 2, qf)
    return gab, K0, K1


def run_live_t3_cdh(tag: str, r: int, qf: int, a0: int, a1: int, M1: int, M2: int, a_sec: int, b_sec: int) -> None:
    t0 = time.perf_counter()
    zeta = prim_r_root(r, qf)
    ga = pow(zeta, a_sec, qf)
    gb = pow(zeta, b_sec, qf)
    gab, K0, K1 = solve_blind_t3_cdh(r, qf, zeta, ga, gb, a0, a1, M1, M2)
    assert gab == pow(zeta, (a_sec * b_sec) % r, qf), f"Blind t=3 CDH mismatch on {tag}"
    Y_tot = a0 * a1
    B0, B1 = Y_tot * M1, Y_tot * M2
    print(f"  [PASS t=3 BIV  ] {tag:<9} r={r:3d} F_{qf:<4} | (a0,a1)=({a0},{a1}), box={B0:2d}x{B1:2d}, (K0,K1)=({K0},{K1}) | Q_0 SHARED 1x | blind g^(ab) EXACT ({time.perf_counter()-t0:.3f}s)")


def certify_multivariate_lambda_deformation() -> None:
    """
    Certify Theorem 3.3's multivariate Lambda in mu_r^d deformation of the auxiliary Q_0 tower:
    On BN_u1 (r=97, F_389) with adversarial 3D weights w = (1, 18, 35), the undeformed coset
    b = (1, 1, 1) has vanishing leading coefficient sum_{v in {-1,1}^3} zeta^{(w.v)^2} == 0 mod 389,
    blocking undeformed Newton square root. Sampling Lambda = (Lambda_1, Lambda_2, Lambda_3) in mu_r^3
    renders all leading coefficients nonzero across the triangular table G_{b, k}^{(j)} and recovers
    the exact undeformed Q_0^{(0)}(q) series via H_b^{(j)} * G_{b,0}^{(j)} = sum_c G_{b^c,0}^{(j+1)}(q^2) G_{c,0}^{(j+1)}(q).
    """
    r, qf = 97, 389
    zeta = prim_r_root(r, qf)
    w = [1, 18, 35]
    d = 3
    nc = 1 << d
    inv_nc = pow(nc, -1, qf)
    K = 10

    # Verify undeformed b = (1, 1, 1) at level 0 vanishes mod 389
    undef_lead_7 = 0
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                u = (s0 * w[0] + s1 * w[1] + s2 * w[2]) % r
                undef_lead_7 = (undef_lead_7 + pow(zeta, (u * u) % r, qf)) % qf
    assert undef_lead_7 == 0, f"Expected undeformed zero lead, got {undef_lead_7}"

    # Sample deterministic Lambda in mu_r^3 from seed and run 2-level (J = 2) deformed triangular table
    rng = random.Random(20261226)
    lam_exps = [rng.randrange(1, r) for _ in range(d)]
    Lam = [pow(zeta, e, qf) for e in lam_exps]
    J = 2
    K_lvl = [K, (K + d) // 2 + 1, (K + 3 * d) // 4 + 2]

    def eval_chi_lam(v: Tuple[int, ...], j: int, k: Optional[int]) -> int:
        u = sum(w[i] * v[i] for i in range(d)) % r
        p2j = pow(2, j, r)
        val = pow(zeta, (p2j * u * u) % r, qf)
        if k is not None:
            p2k = pow(2, k, r)
            for i in range(d):
                if v[i]:
                    val = (val * pow(Lam[i], (p2k * v[i]) % r, qf)) % qf
        return val

    def enum_series(j: int, k: Optional[int], deg: int) -> List[List[int]]:
        arr = [[0] * (deg + 1) for _ in range(nc)]
        rad = math.isqrt(deg)
        for x0 in range(-rad, rad + 1):
            for x1 in range(-rad, rad + 1):
                for x2 in range(-rad, rad + 1):
                    nrm = x0 * x0 + x1 * x1 + x2 * x2
                    if nrm <= deg:
                        mask = (x0 & 1) | ((x1 & 1) << 1) | ((x2 & 1) << 2)
                        arr[mask][nrm] = (arr[mask][nrm] + eval_chi_lam((x0, x1, x2), j, k)) % qf
        return arr

    def lead_coeff(b: int, j: int, k: int) -> Tuple[int, int]:
        ones = [pos for pos in range(d) if (b >> pos) & 1]
        l0 = len(ones)
        acc = 0
        for sm in range(1 << l0):
            xv = [0] * d
            for io, pos in enumerate(ones):
                xv[pos] = 1 if ((sm >> io) & 1) else -1
            acc = (acc + eval_chi_lam(tuple(xv), j, k)) % qf
        return l0, acc

    # Check all leading coefficients of G_{b, k}^{(j)} are nonzero for 0 <= k <= j < J
    for j in range(J):
        for k in range(j + 1):
            for b in range(nc):
                _, lc = lead_coeff(b, j, k)
                assert lc != 0, f"Zero deformed lead at j={j}, k={k}, b={b}"

    # Base level J: build H^{(J)} and G_{., k}^{(J)} for k in 0..J
    H_cur = enum_series(J, None, K_lvl[J])
    G_cur = [enum_series(J, k, K_lvl[J]) for k in range(J + 1)]

    for j in range(J - 1, -1, -1):
        deg = K_lvl[j]
        deg_h = (deg + d) // 2
        sq_deg = deg + d
        hat_H = fwht_fp_polys([H_cur[b][: deg_h + 1] for b in range(nc)], deg_h, qf)

        # Lift G_{., k}^{(j)} for k = 0..j via G_{b, k}^{(j)}(q)^2 = sum_c G_{b^c, k+1}^{(j+1)}(q^2) H_c^{(j+1)}(q^2)
        G_next = []
        for k in range(j + 1):
            hat_G = fwht_fp_polys([G_cur[k + 1][b][: deg_h + 1] for b in range(nc)], deg_h, qf)
            prod_h = [fp_poly_mul(hat_G[i], hat_H[i], deg_h, qf) for i in range(nc)]
            conv = [[(c * inv_nc) % qf for c in poly] for poly in fwht_fp_polys(prod_h, deg_h, qf)]
            Gk_j = []
            for b in range(nc):
                sq_b = [0] * (sq_deg + 1)
                for i, v in enumerate(conv[b]):
                    if 2 * i <= sq_deg:
                        sq_b[2 * i] = v
                l0, lc = lead_coeff(b, j, k)
                Gk_j.append(fp_poly_sqrt_newton(sq_b, l0, lc, deg, qf))
            G_next.append(Gk_j)

        # Recover undeformed H_b^{(j)}(q) from H_b^{(j)}(q) * G_{b,0}^{(j)}(q) = sum_c G_{b^c,0}^{(j+1)}(q^2) G_{c,0}^{(j+1)}(q^2)
        hat_G0 = fwht_fp_polys([G_cur[0][b][: deg_h + 1] for b in range(nc)], deg_h, qf)
        rhs_h = [fp_poly_mul(hat_G0[i], hat_G0[i], deg_h, qf) for i in range(nc)]
        rhs_conv = [[(c * inv_nc) % qf for c in poly] for poly in fwht_fp_polys(rhs_h, deg_h, qf)]

        H_next = []
        for b in range(nc):
            rhs_b = [0] * (sq_deg + 1)
            for i, v in enumerate(rhs_conv[b]):
                if 2 * i <= sq_deg:
                    rhs_b[2 * i] = v
            l0, lc = lead_coeff(b, j, 0)
            d_rem = deg - l0
            num = [rhs_b[2 * l0 + idx] if 2 * l0 + idx < len(rhs_b) else 0 for idx in range(d_rem + 1)]
            den = [G_next[0][b][l0 + idx] if l0 + idx < len(G_next[0][b]) else 0 for idx in range(d_rem + 1)]
            inv_d0 = pow(lc, -1, qf)
            quo = [0] * (d_rem + 1)
            for idx in range(d_rem + 1):
                s = num[idx]
                for m_i in range(1, idx + 1):
                    if den[m_i] and quo[idx - m_i]:
                        s = (s - den[m_i] * quo[idx - m_i]) % qf
                quo[idx] = (s * inv_d0) % qf
            H_next.append([0] * l0 + quo)

        H_cur, G_cur = H_next, G_next

    ref_H0 = enum_series(0, None, K)
    assert [row[: K + 1] for row in H_cur] == ref_H0
    print(
        f"  [PASS LAMBDA ] BN_u1 r=97 F_389 adversarial w=(1,18,35): undeformed lead_7 == 0 (singular), "
        f"multivariate Lambda in mu_97^3 -> 24/24 leads != 0 & Q_0^(0)(q) BIT-EXACT"
    )


def part2_live_t2_cdh_and_parallelogram_rank() -> None:
    sep("PART 2: LIVE BLIND t=2 & t=3 PURE-F_q FORMAL-THETA SUBGROUP-CDH, LAMBDA DEFORMATION & PARALLELOGRAM RANK")
    for tag, r, qf, M1, M2, a_sec, b_sec in [
        ("BN_u1",     97,  389, 2, 2,  41,  73),
        ("BLS12_u4", 241, 1447, 3, 4, 113, 197),
        ("BN_u-2",   349, 3491, 4, 4, 173, 251),
        ("BLS12_u-5",601, 3607, 5, 5, 277, 419),
    ]:
        run_live_t2_cdh(tag, r, qf, 5, M1, M2, a_sec, b_sec, diamond=False)
        run_live_t2_cdh(tag, r, qf, 5, M1, M2, a_sec, b_sec, diamond=True)
    for tag, r, qf, M1, M2, a_sec, b_sec in [
        ("BN_u1",     97,  389, 1, 2,  41,  73),
        ("BLS12_u4", 241, 1447, 2, 2, 113, 197),
    ]:
        run_live_t3_cdh(tag, r, qf, 3, 3, M1, M2, a_sec, b_sec)
    certify_multivariate_lambda_deformation()

    # Certify Parallelogram Separation-Rank Theorem (rank == |V| on intervals/boxes, strictly > |V| on 2D balls)
    for tag, r, qf in [("BN_u1", 97, 389), ("BLS12_u4", 241, 1447)]:
        zeta = prim_r_root(r, qf)
        tests = [
            ("1D AP [0..5]", list(range(6)), 6),
            ("2D Box [0,3)^2", [(x + 11 * y) % r for x in range(3) for y in range(3)], 9),
            ("2D Ball R^2<=4", [(x + 11 * y) % r for x in range(-2, 3) for y in range(-2, 3) if x * x + y * y <= 4], 17),
            ("2D Ball R^2<=5", [(x + 11 * y) % r for x in range(-2, 3) for y in range(-2, 3) if x * x + y * y <= 5], 28),
        ]
        for lbl, V, exp_rk in tests:
            Vset = set(V)
            # Build Fourier-conjugated rank matrix C_{r_idx, d_idx} = a_{(r+d)/2} * a_{(r-d)/2} on support
            inv2 = (r + 1) // 2
            rows = sorted({(u + v) % r for u in Vset for v in Vset})
            cols = sorted({(u - v) % r for u in Vset for v in Vset})
            mat = []
            for rs in rows:
                row = []
                for cs in cols:
                    u = ((rs + cs) * inv2) % r
                    v = ((rs - cs) * inv2) % r
                    row.append(1 if (u in Vset and v in Vset) else 0)
                mat.append(row)
            rk = fp_matrix_rank(mat, qf)
            assert rk == exp_rk and rk >= len(Vset)
            note = "== |V| (EXACT TIGHT)" if rk == len(Vset) else f"> |V| (+{rk - len(Vset)} BALL INFLATION!)"
            print(f"  [PASS RANK] {tag:<8} {lbl:<16} | |V|={len(Vset):2d} | rank(M_Psi)={rk:2d} {note}")


# =============================================================================
# PART 3: SELF-CONTAINED LEVEL-2 THETA + 11/11 BT-RIEMANN + PHASE TRIPLET + M_3/M_5
# =============================================================================

def poly_trim_p(a: List[int], p: int) -> List[int]:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul_p(a: List[int], b: List[int], p: int) -> List[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim_p(res, p)


def poly_divmod_p(a: List[int], b: List[int], p: int) -> Tuple[List[int], List[int]]:
    a, b = poly_trim_p(list(a), p), poly_trim_p(list(b), p)
    db, inv_lb = len(b) - 1, pow(b[-1], -1, p)
    q = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        sh = len(a) - 1 - db
        cf = (a[-1] * inv_lb) % p
        q[sh] = cf
        for i in range(db + 1):
            a[sh + i] = (a[sh + i] - cf * b[i]) % p
        a = poly_trim_p(a, p)
    return poly_trim_p(q, p), a


def poly_gcd_p(a: List[int], b: List[int], p: int) -> List[int]:
    a, b = poly_trim_p(a, p), poly_trim_p(b, p)
    while b:
        _, r = poly_divmod_p(a, b, p)
        a, b = b, r
    if a:
        inv_l = pow(a[-1], -1, p)
        a = [(c * inv_l) % p for c in a]
    return a


def poly_powmod_p(base: List[int], exp: int, mod: List[int], p: int) -> List[int]:
    res, b = [1], poly_divmod_p(base, mod, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod_p(poly_mul_p(res, b, p), mod, p)[1]
        b = poly_divmod_p(poly_mul_p(b, b, p), mod, p)[1]
        exp >>= 1
    return res


def poly_is_irred(f: List[int], p: int) -> bool:
    deg = len(f) - 1
    xk = [0, 1]
    for k in range(1, deg + 1):
        xk = poly_powmod_p(xk, p, f, p)
        if k <= deg // 2:
            diff = [((xk[i] if i < len(xk) else 0) - (1 if i == 1 else 0)) % p for i in range(max(len(xk), 2))]
            if len(poly_gcd_p(diff, f, p)) > 1:
                return False
    return xk == [0, 1]


def find_irred(p: int, m: int) -> List[int]:
    if m == 1:
        return [0, 1]
    for c0 in range(1, p):
        f = [c0] + [0] * (m - 1) + [1]
        if poly_is_irred(f, p):
            return f
    for c1 in range(1, p):
        for c0 in range(1, p):
            f = [c0, c1] + [0] * (m - 2) + [1]
            if poly_is_irred(f, p):
                return f
    raise RuntimeError("No irreducible poly found")


class ExtField:
    def __init__(self, p: int, mod: List[int]):
        self.p, self.mod, self.m = p, poly_trim_p(mod, p), len(mod) - 1
        self.q = p ** self.m
        self.zero = (0,) * self.m
        self.one = (1,) + (0,) * (self.m - 1)
        self.inv2 = self.from_int(pow(2, -1, p))

    def from_int(self, c: int):
        return (c % self.p,) + (0,) * (self.m - 1)

    def is_zero(self, a):
        return a == self.zero

    def add(self, a, b):
        p = self.p
        return tuple((x + y) % p for x, y in zip(a, b))

    def sub(self, a, b):
        p = self.p
        return tuple((x - y) % p for x, y in zip(a, b))

    def neg(self, a):
        p = self.p
        return tuple((-x) % p for x in a)

    def mul(self, a, b):
        p, m, mod = self.p, self.m, self.mod
        tmp = [0] * (2 * m - 1)
        for i in range(m):
            ai = a[i]
            if ai:
                for j in range(m):
                    tmp[i + j] += ai * b[j]
        for i in range(len(tmp)):
            tmp[i] %= p
        for i in range(2 * m - 2, m - 1, -1):
            ci = tmp[i]
            if ci:
                sh = i - m
                for j in range(m):
                    if mod[j]:
                        tmp[sh + j] = (tmp[sh + j] - ci * mod[j]) % p
                tmp[i] = 0
        return tuple(tmp[:m])

    def sqr(self, a):
        return self.mul(a, a)

    def pow(self, a, e):
        res, b = self.one, a
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            b = self.sqr(b)
            e >>= 1
        return res

    def inv(self, a):
        p = self.p
        r0, r1 = list(self.mod), poly_trim_p(list(a), p)
        t0, t1 = [], [1]
        while r1:
            q, r2 = poly_divmod_p(r0, r1, p)
            qt = poly_mul_p(q, t1, p)
            t2 = poly_trim_p([((t0[i] if i < len(t0) else 0) - (qt[i] if i < len(qt) else 0)) % p for i in range(max(len(t0), len(qt)))], p)
            r0, r1, t0, t1 = r1, r2, t1, t2
        inv_c = pow(r0[0], -1, p)
        t0 = [(c * inv_c) % p for c in t0]
        return tuple(t0 + [0] * (self.m - len(t0)))

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def is_square(self, a):
        return True if self.is_zero(a) else self.pow(a, (self.q - 1) // 2) == self.one

    def sqrt(self, a):
        if self.is_zero(a):
            return self.zero
        if not self.is_square(a):
            return None
        q = self.q
        if q % 4 == 3:
            return self.pow(a, (q + 1) // 4)
        s, e = q - 1, 0
        while s % 2 == 0:
            s //= 2
            e += 1
        rng = random.Random(42 + self.p + self.m)
        while True:
            z = tuple(rng.randrange(self.p) for _ in range(self.m))
            if not self.is_zero(z) and not self.is_square(z):
                break
        c, x, t, re = self.pow(z, s), self.pow(a, (s + 1) // 2), self.pow(a, s), e
        while t != self.one:
            tt, i = t, 0
            while tt != self.one:
                tt = self.sqr(tt)
                i += 1
            b = c
            for _ in range(re - i - 1):
                b = self.sqr(b)
            x, c, t, re = self.mul(x, b), self.sqr(b), self.mul(t, self.sqr(b)), i
        return x

    def find_roots_cubic(self, a4: int, a6: int):
        f = [self.from_int(a6), self.from_int(a4), self.zero, self.one]
        def pt(v):
            v = list(v)
            while v and self.is_zero(v[-1]):
                v.pop()
            return v
        def pm(a, b):
            if not a or not b:
                return []
            res = [self.zero] * (len(a) + len(b) - 1)
            for i, ai in enumerate(a):
                if not self.is_zero(ai):
                    for j, bj in enumerate(b):
                        if not self.is_zero(bj):
                            res[i + j] = self.add(res[i + j], self.mul(ai, bj))
            return pt(res)
        def pdm(a, b):
            a, b = pt(a), pt(b)
            db, inv_lb = len(b) - 1, self.inv(b[-1])
            q = [self.zero] * max(0, len(a) - db)
            while len(a) - 1 >= db and a:
                sh = len(a) - 1 - db
                cf = self.mul(a[-1], inv_lb)
                q[sh] = cf
                for i in range(db + 1):
                    a[sh + i] = self.sub(a[sh + i], self.mul(cf, b[i]))
                a = pt(a)
            return pt(q), a
        def pgcd(a, b):
            a, b = pt(a), pt(b)
            while b:
                _, r = pdm(a, b)
                a, b = b, r
            if a:
                inv_l = self.inv(a[-1])
                a = [self.mul(c, inv_l) for c in a]
            return a
        def ppow(base, exp, mod):
            res, b = [self.one], pdm(base, mod)[1]
            while exp > 0:
                if exp & 1:
                    res = pdm(pm(res, b), mod)[1]
                b = pdm(pm(b, b), mod)[1]
                exp >>= 1
            return res

        xq = ppow([self.zero, self.one], self.q, f)
        diff = list(xq) + [self.zero] * max(0, 2 - len(xq))
        diff[1] = self.sub(diff[1], self.one)
        g = pgcd(diff, f)
        roots, stack, rng = [], [g], random.Random(777 + self.p + self.m)
        while stack:
            h = stack.pop()
            deg = len(h) - 1
            if deg <= 0:
                continue
            if deg == 1:
                roots.append(self.neg(self.div(h[0], h[1])))
                continue
            while True:
                c = tuple(rng.randrange(self.p) for _ in range(self.m))
                pw = ppow([c, self.one], (self.q - 1) // 2, h) or [self.zero]
                pw[0] = self.sub(pw[0], self.one)
                d = pgcd(pw, h)
                if 0 < len(d) - 1 < deg:
                    qp, _ = pdm(h, d)
                    stack.extend([d, qp])
                    break
        return roots


class Level2ThetaPair:
    def __init__(self, p: int, a4: int, a6: int):
        chosen = None
        for m in (3, 6, 12, 24):
            F = ExtField(p, find_irred(p, m))
            roots = F.find_roots_cubic(a4, a6)
            if len(roots) < 3:
                continue
            for e1, e2, e3 in [
                (roots[0], roots[1], roots[2]), (roots[0], roots[2], roots[1]),
                (roots[1], roots[0], roots[2]), (roots[1], roots[2], roots[0]),
                (roots[2], roots[0], roots[1]), (roots[2], roots[1], roots[0]),
            ]:
                mu = F.div(F.sub(e3, e1), F.sub(e2, e1))
                s = F.sqrt(mu)
                if s is None:
                    continue
                for sc in (s, F.neg(s)):
                    den = F.add(F.one, sc)
                    if F.is_zero(den):
                        continue
                    t = F.sqrt(F.div(F.sub(F.one, sc), den))
                    if t is None:
                        continue
                    for tc in (t, F.neg(t)):
                        a, b = F.one, tc
                        A = F.sqrt(F.add(F.sqr(a), F.sqr(b)))
                        B = F.sqrt(F.mul(F.from_int(2), F.mul(a, b)))
                        if A is not None and B is not None and not F.is_zero(F.add(a, b)) and not F.is_zero(F.sub(a, b)):
                            chosen = (F, e1, e2, a, b, A, B)
                            break
                    if chosen:
                        break
                if chosen:
                    break
            if chosen:
                break
        assert chosen is not None
        self.F, self.e1, self.e2, self.a, self.b, self.A, self.B = chosen
        F = self.F
        self.invA, self.invB = F.inv(self.A), F.inv(self.B)
        self.c_leg = F.div(F.sub(F.sqr(self.a), F.sqr(self.b)), F.add(F.sqr(self.a), F.sqr(self.b)))

    def weierstrass_to_theta(self, P_fp):
        F = self.F
        X = F.div(F.sub(F.from_int(P_fp[0]), self.e1), F.sub(self.e2, self.e1))
        X0, X1 = F.mul(self.a, F.sub(X, self.c_leg)), F.mul(self.b, F.add(X, self.c_leg))
        return (F.one, F.mul(X1, F.inv(X0))) if not F.is_zero(X0) else (F.zero, F.one)

    def phi(self, th):
        F = self.F
        x0, x1 = th
        return (F.mul(F.add(F.sqr(x0), F.sqr(x1)), self.invA), F.mul(F.mul(F.from_int(2), F.mul(x0, x1)), self.invB))

    def dadd_E(self, thU, thV, thUmV):
        F = self.F
        u0p, u1p = self.phi(thU)
        v0p, v1p = self.phi(thV)
        p0, p1 = F.mul(u0p, v0p), F.mul(u1p, v1p)
        Sp, Sm = F.add(p0, p1), F.sub(p0, p1)
        ym0, ym1 = F.add(thUmV[0], thUmV[1]), F.sub(thUmV[0], thUmV[1])
        yp0, yp1 = F.div(Sp, ym0), F.div(Sm, ym1)
        return (F.mul(F.add(yp0, yp1), F.inv2), F.mul(F.sub(yp0, yp1), F.inv2))


def ec_add(P, Q, a4, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a4) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, a4, p):
    R, Q = None, P
    while k > 0:
        if k & 1: R = ec_add(R, Q, a4, p)
        Q = ec_add(Q, Q, a4, p)
        k >>= 1
    return R


def build_periodic_theta(model: Level2ThetaPair, p: int, b6: int, r: int):
    P_fp = None
    for x in range(p):
        rhs = (x * x * x + b6) % p
        y = next((yy for yy in range(1, p) if (yy * yy) % p == rhs), None)
        if y is not None and ec_mul(r, (x, y), 0, p) is None:
            P_fp = (x, y)
            break
    F = model.F
    th0, th1_raw = (model.a, model.b), model.weierstrass_to_theta(P_fp)
    seq = [th0, th1_raw]
    for n in range(2, r + 1):
        seq.append(model.dadd_E(seq[n - 1], th1_raw, seq[n - 2]))
    rho = F.div(seq[r][0], th0[0])
    if rho == F.one:
        alpha = F.one
    else:
        M = F.q - 1
        while M % r == 0:
            M //= r
        assert F.pow(rho, M) == F.one
        alpha = F.pow(rho, pow((r * r) % M, -1, M))
    ia = F.inv(alpha)
    th1 = (F.mul(th1_raw[0], ia), F.mul(th1_raw[1], ia))
    chk = [th0, th1]
    for n in range(2, r + 1):
        chk.append(model.dadd_E(chk[n - 1], th1, chk[n - 2]))
    assert chk[r] == th0
    return chk[:r]


def subset_conv_fp(A, B, r_bits: int, deg: int, p: int):
    R = 1 << r_bits
    pop = [bin(s).count("1") for s in range(R)]
    fh = [[[0] * (deg + 1) for _ in range(R)] for _ in range(r_bits + 1)]
    gh = [[[0] * (deg + 1) for _ in range(R)] for _ in range(r_bits + 1)]
    for s in range(R):
        k = pop[s]
        fh[k][s] = list(A[s][: deg + 1]) + [0] * max(0, deg + 1 - len(A[s]))
        gh[k][s] = list(B[s][: deg + 1]) + [0] * max(0, deg + 1 - len(B[s]))
    for k in range(r_bits + 1):
        for i in range(r_bits):
            bit = 1 << i
            for s in range(R):
                if s & bit:
                    t = s ^ bit
                    for j in range(deg + 1):
                        fh[k][s][j] = (fh[k][s][j] + fh[k][t][j]) % p
                        gh[k][s][j] = (gh[k][s][j] + gh[k][t][j]) % p
    hh = [[[0] * (deg + 1) for _ in range(R)] for _ in range(r_bits + 1)]
    for k in range(r_bits + 1):
        for s in range(R):
            acc = [0] * (deg + 1)
            for j in range(k + 1):
                pr = fp_poly_mul(fh[j][s], gh[k - j][s], deg, p)
                for idx in range(deg + 1):
                    acc[idx] = (acc[idx] + pr[idx]) % p
            hh[k][s] = acc
    for k in range(r_bits + 1):
        for i in range(r_bits):
            bit = 1 << i
            for s in range(R):
                if s & bit:
                    t = s ^ bit
                    for j in range(deg + 1):
                        hh[k][s][j] = (hh[k][s][j] - hh[k][t][j]) % p
    return [hh[pop[s]][s] for s in range(R)]


def certify_bt_quad(tag: str, r: int, qf: int, r_bits: int, K: int) -> None:
    t0 = time.perf_counter()
    zeta = prim_r_root(r, qf)
    L, R = 3 ** r_bits, 1 << r_bits
    K_lvls = [K]
    while K_lvls[-1] > 4:
        K_lvls.append((K_lvls[-1] + 2) // 2)
    J = len(K_lvls) - 1

    def eval_fS(z: int, S: int, ell: int) -> int:
        p2 = pow(2, ell, r)
        val = pow(zeta, (p2 * z * z) % r, qf)
        for i in range(r_bits):
            if (S >> i) & 1:
                st = (p2 * 2 * (3 ** i) * z) % r
                val = (val * ((pow(zeta, st, qf) + pow(zeta, (r - st) % r, qf)) % qf)) % qf
        return val

    kJ = K_lvls[J]
    A = [[[0] * (kJ + 1) for _ in range(R)] for _ in range(2)]
    for z in range(-math.isqrt(kJ), math.isqrt(kJ) + 1):
        for S in range(R):
            A[z & 1][S][z * z] = (A[z & 1][S][z * z] + eval_fS(z, S, J)) % qf
    for ell in range(J - 1, -1, -1):
        kc = K_lvls[ell]
        dh, sqd = (kc + 2) // 2, kc + 2
        A0h, A1h = [A[0][S][: dh + 1] for S in range(R)], [A[1][S][: dh + 1] for S in range(R)]
        c00, c11, c01 = subset_conv_fp(A0h, A0h, r_bits, dh, qf), subset_conv_fp(A1h, A1h, r_bits, dh, qf), subset_conv_fp(A0h, A1h, r_bits, dh, qf)
        new_A = [[None] * R for _ in range(2)]
        for S in range(R):
            sq0, sq1 = [0] * (sqd + 1), [0] * (sqd + 1)
            for i in range(dh + 1):
                if 2 * i <= sqd:
                    sq0[2 * i] = (c00[S][i] + c11[S][i]) % qf
                    sq1[2 * i] = (2 * c01[S][i]) % qf
            new_A[0][S] = fp_poly_sqrt_newton(sq0, 0, eval_fS(0, S, ell), kc, qf)
            new_A[1][S] = fp_poly_sqrt_newton(sq1, 1, (eval_fS(1, S, ell) + eval_fS(-1, S, ell)) % qf, kc, qf)
        A = new_A
    got = [sum(A[0][S][k] + A[1][S][k] for S in range(R)) % qf for k in range(K + 1)]
    ref = [0] * (K + 1)
    hL = (L - 1) // 2
    for z in range(-math.isqrt(K), math.isqrt(K) + 1):
        psi = sum(pow(zeta, (2 * v * z) % r, qf) for v in range(-hL, hL + 1)) % qf
        ref[z * z] = (ref[z * z] + pow(zeta, (z * z) % r, qf) * psi) % qf
    assert got == ref
    print(f"  [PASS BT-QUAD ] {tag:<8} r={r:3d} F_{qf:<4} | L=3^{r_bits}={L:2d} -> R=2^{r_bits}={R:2d} ({L/R:4.2f}x, L^{math.log(R)/math.log(L):.4f}) | Untwisted | BIT-EXACT ({time.perf_counter()-t0:.3f}s)")


def certify_bt_riemann_ecdlp(tag: str, p: int, b6: int, r: int, r_bits: int, K: int) -> None:
    t0 = time.perf_counter()
    model = Level2ThetaPair(p, 0, b6)
    F = model.F
    Th_E = build_periodic_theta(model, p, b6, r)
    Y_E = [(F.add(th[0], th[1]), F.sub(th[0], th[1])) for th in Th_E]
    X_Ep = [model.phi(th) for th in Th_E]
    L, R = 3 ** r_bits, 1 << r_bits
    pop = [bin(s).count("1") for s in range(R)]
    w_step, Delta = 7, 11

    def fm_mul(A, B, deg):
        out = [F.zero] * (deg + 1)
        for i in range(min(len(A), deg + 1)):
            if A[i] != F.zero:
                for j in range(min(len(B), deg + 1 - i)):
                    if B[j] != F.zero:
                        out[i + j] = F.add(out[i + j], F.mul(A[i], B[j]))
        return out

    def fm_sqrt(sq, l0, lead, deg):
        if l0 > deg:
            return [F.zero] * (deg + 1)
        d_rem = deg - l0
        H = [sq[2 * l0 + k] if (2 * l0 + k < len(sq)) else F.zero for k in range(d_rem + 1)]
        assert F.sqr(lead) == H[0]
        inv_l = F.inv(lead)
        u = [lead] + [F.zero] * d_rem
        for k in range(1, d_rem + 1):
            s = F.zero
            for i in range(1, k):
                s = F.add(s, F.mul(u[i], u[k - i]))
            u[k] = F.mul(F.mul(F.sub(H[k], s), inv_l), F.inv2)
        return [F.zero] * l0 + u

    def sconv_fm(Al, Bl, deg):
        fh = [[[F.zero] * (deg + 1) for _ in range(R)] for _ in range(r_bits + 1)]
        gh = [[[F.zero] * (deg + 1) for _ in range(R)] for _ in range(r_bits + 1)]
        for s in range(R):
            k = pop[s]
            fh[k][s] = list(Al[s][: deg + 1]) + [F.zero] * max(0, deg + 1 - len(Al[s]))
            gh[k][s] = list(Bl[s][: deg + 1]) + [F.zero] * max(0, deg + 1 - len(Bl[s]))
        for k in range(r_bits + 1):
            for i in range(r_bits):
                bit = 1 << i
                for s in range(R):
                    if s & bit:
                        t = s ^ bit
                        for j in range(deg + 1):
                            fh[k][s][j] = F.add(fh[k][s][j], fh[k][t][j])
                            gh[k][s][j] = F.add(gh[k][s][j], gh[k][t][j])
        hh = [[[F.zero] * (deg + 1) for _ in range(R)] for _ in range(r_bits + 1)]
        for k in range(r_bits + 1):
            for s in range(R):
                acc = [F.zero] * (deg + 1)
                for j in range(k + 1):
                    pr = fm_mul(fh[j][s], gh[k - j][s], deg)
                    for idx in range(deg + 1):
                        acc[idx] = F.add(acc[idx], pr[idx])
                hh[k][s] = acc
        for k in range(r_bits + 1):
            for i in range(r_bits):
                bit = 1 << i
                for s in range(R):
                    if s & bit:
                        t = s ^ bit
                        for j in range(deg + 1):
                            hh[k][s][j] = F.sub(hh[k][s][j], hh[k][t][j])
        return [hh[pop[s]][s] for s in range(R)]

    def eval_CS(z: int, S: int, ell: int):
        tbl = X_Ep if (ell & 1) else Y_E
        sc = pow(2, ell // 2, r)
        u0 = (sc * w_step * z) % r
        act = [i for i in range(r_bits) if (S >> i) & 1]
        c0, c1 = F.zero, F.zero
        for mask in range(1 << len(act)):
            sh = 0
            for idx, bi in enumerate(act):
                st = (sc * (3 ** bi) * Delta) % r
                sh = (sh + st) if ((mask >> idx) & 1) else (sh - st)
            pt = tbl[(u0 + sh) % r]
            c0, c1 = F.add(c0, pt[0]), F.add(c1, pt[1])
        return (c0, c1)

    K_lvls = [K]
    while K_lvls[-1] > 4:
        K_lvls.append((K_lvls[-1] + 2) // 2)
    J = len(K_lvls) - 1
    kJ = K_lvls[J]
    A = [[[[F.zero] * (kJ + 1) for _ in range(R)] for _ in range(2)] for _ in range(2)]
    for z in range(-math.isqrt(kJ), math.isqrt(kJ) + 1):
        for S in range(R):
            v0, v1 = eval_CS(z, S, J)
            A[z & 1][0][S][z * z] = F.add(A[z & 1][0][S][z * z], v0)
            A[z & 1][1][S][z * z] = F.add(A[z & 1][1][S][z * z], v1)
    for ell in range(J - 1, -1, -1):
        kc = K_lvls[ell]
        dh, sqd = (kc + 2) // 2, kc + 2
        c00 = [sconv_fm([A[0][b][S][: dh + 1] for S in range(R)], [A[0][b][S][: dh + 1] for S in range(R)], dh) for b in (0, 1)]
        c11 = [sconv_fm([A[1][b][S][: dh + 1] for S in range(R)], [A[1][b][S][: dh + 1] for S in range(R)], dh) for b in (0, 1)]
        c01 = [sconv_fm([A[0][b][S][: dh + 1] for S in range(R)], [A[1][b][S][: dh + 1] for S in range(R)], dh) for b in (0, 1)]
        new_A = [[[None] * R for _ in range(2)] for _ in range(2)]
        sc_o = F.inv2 if (ell & 1) else F.one
        for S in range(R):
            l0 = eval_CS(0, S, ell)
            lp, lm = eval_CS(1, S, ell), eval_CS(-1, S, ell)
            l1 = (F.add(lp[0], lm[0]), F.add(lp[1], lm[1]))
            for chi in (0, 1):
                sq0, sq1 = [F.zero] * (sqd + 1), [F.zero] * (sqd + 1)
                for i in range(dh + 1):
                    if 2 * i <= sqd:
                        t00, t01 = F.add(c00[0][S][i], c11[0][S][i]), F.add(c00[1][S][i], c11[1][S][i])
                        t10, t11 = F.add(c01[0][S][i], c01[0][S][i]), F.add(c01[1][S][i], c01[1][S][i])
                        sq0[2 * i] = F.mul(F.add(t00, t01) if chi == 0 else F.sub(t00, t01), sc_o)
                        sq1[2 * i] = F.mul(F.add(t10, t11) if chi == 0 else F.sub(t10, t11), sc_o)
                new_A[0][chi][S] = fm_sqrt(sq0, 0, l0[chi], kc)
                new_A[1][chi][S] = fm_sqrt(sq1, 1, l1[chi], kc)
        A = new_A
    got = [[F.zero] * (K + 1) for _ in range(2)]
    for chi in (0, 1):
        for k in range(K + 1):
            acc = F.zero
            for S in range(R):
                acc = F.add(acc, F.add(A[0][chi][S][k], A[1][chi][S][k]))
            got[chi][k] = acc
    ref = [[F.zero] * (K + 1) for _ in range(2)]
    hL = (L - 1) // 2
    for z in range(-math.isqrt(K), math.isqrt(K) + 1):
        for lv in range(-hL, hL + 1):
            pt = Y_E[(w_step * z + lv * Delta) % r]
            ref[0][z * z], ref[1][z * z] = F.add(ref[0][z * z], pt[0]), F.add(ref[1][z * z], pt[1])
    assert got == ref
    print(f"  [PASS BT-ECDLP] {tag:<8} p={p:3d}, r={r:3d}, F_{{p^{F.m:<2}}} | L=3^{r_bits}={L:2d} -> R=2^{r_bits}={R:2d} ({L/R:4.2f}x) | UNIT WTS 1 | BIT-EXACT ({time.perf_counter()-t0:.3f}s)")


def certify_phase_triplet_and_column_sum_obstruction() -> None:
    # Verify exact global integer minimum of ln(m+3)/ln(2m+1) is m = 13 (L = 27 -> R = 16, exp = (4/3)log_3 2 = 0.841240)
    best_m = min(range(1, 200), key=lambda m: math.log(m + 3) / math.log(2 * m + 1))
    assert best_m == 13
    exp_trip = math.log(16) / math.log(27)
    assert abs(exp_trip - (4.0 / 3.0) * math.log(2) / math.log(3)) < 1e-12
    # Certify exact r=3 phase-weighted triplet closure in F_389 (generic linear phase z = 5)
    p = 389
    z = 5
    # Basis of W_3 (dim 16): E_13 = {e_0, e_k + e_{-k} for k=1..13} (14 vecs) + {g_0, g_1} (2 odd-parity vecs)
    # Check normalized duplication D(f) = sum_{u,v} f_u f_v e_{(u+v)/2} tensor e_{(u-v)/2} lies in W_3 tensor W_3
    # for parity-homogeneous basis: e_0 (even), c_k = e_k + e_{-k} (parity k mod 2), g_0 (even), g_1 (odd)!
    idx_map = {n: n + 13 for n in range(-13, 14)}  # 27 coordinates
    basis = []
    # e_0
    v = [0] * 27; v[idx_map[0]] = 1; basis.append(v)
    # c_k = e_k + e_{-k}
    for k in range(1, 14):
        v = [0] * 27; v[idx_map[k]] = 1; v[idx_map[-k]] = 1; basis.append(v)
    # g_0 (even k in 2..12), g_1 (odd k in 1..13)
    for par in (0, 1):
        v = [0] * 27
        for k in range(1, 14):
            if k % 2 == par:
                coeff = (pow(z, k, p) - pow(z, -k, p)) % p
                v[idx_map[k]] = coeff
                v[idx_map[-k]] = (-coeff) % p
        basis.append(v)
    assert len(basis) == 16 and fp_matrix_rank(basis, p) == 16
    # Verify target Psi_3(z) = sum_{v=-13}^{13} z^v e_v lies in W_3!
    psi = [pow(z, v, p) if v >= 0 else pow(z, -v * (p - 2), p) for v in range(-13, 14)]
    assert fp_matrix_rank(basis + [psi], p) == 16
    # Verify D(f) in W_3 tensor W_3 for EVERY basis vector f in basis!
    for f in basis:
        supp = [n for n in range(-13, 14) if f[idx_map[n]] != 0]
        # All pairs (u, v) in supp have same parity => (u+v)/2, (u-v)/2 in [-13..13]!
        mat_D = [[0] * 27 for _ in range(27)]
        for u in supp:
            for wv in supp:
                assert (u + wv) % 2 == 0
                a, b = (u + wv) // 2, (u - wv) // 2
                mat_D[idx_map[a]][idx_map[b]] = (mat_D[idx_map[a]][idx_map[b]] + f[idx_map[u]] * f[idx_map[wv]]) % p
        # Every row and every column of mat_D must lie in span(basis)!
        for row in mat_D:
            if any(row):
                assert fp_matrix_rank(basis + [row], p) == 16
        for c in range(27):
            col = [mat_D[r_i][c] for r_i in range(27)]
            if any(col):
                assert fp_matrix_rank(basis + [col], p) == 16
    print(f"  [PASS TRIPLET ] Unique min m={best_m} (L=27 -> R=16, exp={exp_trip:.6f}): 16/16 D(f) in W_3 tensor W_3 BIT-EXACT")

    # Certify Tightened Arbitrary-Weight Closure Constant |B| <= 3 * L^{1 / (2 - log_3 2)} across all odd L in [1..501]
    beta_arb = math.log(3.0) / math.log(4.5)
    for H in range(0, 251):
        L_len = 2 * H + 1
        k_blk = int(math.floor(math.log(L_len) / math.log(4.5) + 1e-12))
        m_blk = int(math.ceil((L_len / (3 ** k_blk) - 1.0) / 2.0 - 1e-12))
        b_cnt = (2 ** k_blk) * (2 * m_blk + 1) + 2 * ((3 ** k_blk) - (2 ** k_blk))
        assert b_cnt <= 3.0 * (L_len ** beta_arb) + 1e-9, f"Bound failed at L={L_len}: {b_cnt} > {3.0 * (L_len ** beta_arb)}"
    print(f"  [PASS ARB-BND ] Tightened arbitrary-weight bound |B| <= 3 * L^(1/(2-log_3 2)) verified for all odd L in [1..501]")

    # Column-Sum Obstruction check on quaternionic M_3 (4x4), Gaussian M_5 (2x2), and 3x3 M_9
    M3 = [[-1, 1, 1, 0], [-1, -1, 0, 1], [-1, 0, -1, -1], [0, 1, -1, 1]]
    for i in range(4):
        for j in range(4):
            dot = sum(M3[k][i] * M3[k][j] for k in range(4))
            assert dot == (3 if i == j else 0)
    cs3 = [sum(M3[k][j] for k in range(4)) for j in range(4)]
    M5 = [[1, 2], [-2, 1]]
    cs5 = [sum(M5[k][j] for k in range(2)) for j in range(2)]
    M9 = [[2, -1, 2], [2, 2, -1], [-1, 2, 2]]
    for i in range(3):
        for j in range(3):
            assert sum(M9[k][i] * M9[k][j] for k in range(3)) == (9 if i == j else 0)
    cs9 = [sum(M9[k][j] for k in range(3)) for j in range(3)]
    assert cs9 == [3, 3, 3] and any((2 * M9[i][j]) % 3 != 0 for i in range(3) for j in range(3))
    nz3 = {abs(c) for c in cs3 if c != 0}
    nz5 = {abs(c) for c in cs5 if c != 0}
    assert len(nz3) > 1 and len(nz5) > 1
    print(f"  [PASS COL-SUM ] M_3 col-sums={cs3}, M_5 col-sums={cs5} (no common s); M_9 col-sums={cs9} (s=3 fails s | 2 M_ij)")


def part3_bt_riemann_and_obstructions() -> None:
    sep("PART 3: 11/11 LIVE BIT-EXACT BT-RIEMANN LEAF SHARING (L^{0.630930}) + PHASE TRIPLET (L^{0.841240}) + COL-SUM SEAL")
    for tag, r, qf, rb in [("BN_u1", 97, 389, 1), ("BN_u1", 97, 389, 2), ("BN_u1", 97, 389, 3),
                           ("BLS12_u4", 241, 1447, 3), ("BLS12_u4", 241, 1447, 4)]:
        certify_bt_quad(tag, r, qf, rb, K=16)
    for tag, p, b6, r, rb, K in [("BN_u1", 103, 5, 97, 1, 16), ("BN_u1", 103, 5, 97, 2, 16), ("BN_u1", 103, 5, 97, 3, 16),
                                 ("BLS12_u4", 727, 7, 241, 2, 16), ("BLS12_u4", 727, 7, 241, 3, 16), ("BLS12_u4", 727, 7, 241, 4, 12)]:
        certify_bt_riemann_ecdlp(tag, p, b6, r, rb, K)
    certify_phase_triplet_and_column_sum_obstruction()


def main() -> None:
    part1_unconditional_gauss_circulant()
    part2_live_t2_cdh_and_parallelogram_rank()
    part3_bt_riemann_and_obstructions()
    print("\nALL_STANDALONE_PURE_FQ_CDH_AND_BT_SHARING_CHECKS_PASSED")


if __name__ == "__main__":
    main()
