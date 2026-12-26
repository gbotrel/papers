#!/usr/bin/env python3
"""
verify_variational_constants.py — Standalone Verification of Variational Constants
==================================================================================
Zero-dependency, pure-stdlib Python 3 (run with PYTHONDONTWRITEBYTECODE=1).

Certifies using 50-digit Decimal arithmetic and golden-section cross-checks:
  1. Variational constants for hybrid early-abort ECM + (batch) GNFS splitting:
       - Pure EA-ECM floor:            (4/3)^{1/3}  ~= 1.100642416298
       - Pure naive-ECM floor:         3^{1/3}      ~= 1.442249570307
       - Hybrid EA-ECM + std GNFS:     (64/57)^{1/3} ~= 1.039365681224 (theta* = 3/19)
       - Hybrid EA-ECM + Coppersmith:  ~= 1.037529832895 (theta* ~= 0.162349131933)
  2. Exact radical thresholds and three-regime shared-rational batch-GNFS law:
       - Regime I/II join:             lambda_crit = (sqrt(7)/18)^{2/3}, T = 7*lambda_crit
       - Coppersmith plateau:          b_a* = ((2+sqrt(6))/6)^{2/3}, c_per* = 2*b_a*
       - Independent GNFS onset:       c_ind = 17*sqrt(2)/16 (theta_onset = 3/19),
         with exact cubic M^3 - (64/57)^{1/3}*M^2 - (2/57)*c_1^2 = 0 on [0, c_ind]
       - Shared-rational batch onset:  c_batch = sqrt(2)/2 + sqrt(6)/3
         (theta_onset = (9 - 4*sqrt(3))/11)
  3. Master complexity curve M*(c_1) across representative c_1 >= 0 (Table 2),
     including Bulgaru (2026) pure-characteristic formal theta doubling (c_1 ~= 10.258).
  4. Imaginary quadratic class group Cl(Delta) 2^{-1/3} scaling (Theorem 3)
     and intrinsic-gamma SNFS-divisor law (Proposition 1).
"""

import decimal
import math
import sys
from decimal import Decimal
from typing import Tuple

sys.dont_write_bytecode = True
decimal.getcontext().prec = 55


def cbrt_dec(x: Decimal) -> Decimal:
    return x ** (Decimal(1) / Decimal(3))


def dec_sqrt(x: Decimal) -> Decimal:
    return x.sqrt()


D_SQRT2 = dec_sqrt(Decimal(2))
D_SQRT3 = dec_sqrt(Decimal(3))
D_SQRT6 = dec_sqrt(Decimal(6))
D_SQRT7 = dec_sqrt(Decimal(7))

D_GNFS = cbrt_dec(Decimal(64) / Decimal(9))
D_COP = cbrt_dec(Decimal(92) + Decimal(26) * dec_sqrt(Decimal(13))) / Decimal(3)
D_SNFS = cbrt_dec(Decimal(32) / Decimal(9))
D_EA_FLOOR = cbrt_dec(Decimal(4) / Decimal(3))
D_NAIVE_FLOOR = cbrt_dec(Decimal(3))
D_HYBRID_GNFS = cbrt_dec(Decimal(64) / Decimal(57))
D_TWO_INV_CBRT = cbrt_dec(Decimal(1) / Decimal(2))

# Exact algebraic thresholds
D_LAM_CRIT = cbrt_dec((D_SQRT7 / Decimal(18)) ** 2)
D_T_CRIT = Decimal(7) * D_LAM_CRIT
D_C_IND = Decimal(17) * D_SQRT2 / Decimal(16)
D_TH_IND = Decimal(3) / Decimal(19)
D_C_BATCH = D_SQRT2 / Decimal(2) + D_SQRT6 / Decimal(3)
D_TH_BATCH = (Decimal(9) - Decimal(4) * D_SQRT3) / Decimal(11)

C_GNFS = float(D_GNFS)
C_EA_FLOOR = float(D_EA_FLOOR)


def M_hybrid_floor_dec(c_fac: Decimal) -> Tuple[Decimal, Decimal, Decimal]:
    a = Decimal(4) / Decimal(3)
    b = c_fac ** 3
    theta_star = a / (a + b)
    M_star = cbrt_dec(a * b / (a + b))
    beta1_star = cbrt_dec(Decimal(3) / Decimal(4)) * (
        (Decimal(1) - theta_star) ** (Decimal(2) / Decimal(3))
    )
    return M_star, theta_star, beta1_star


def M0_dec(c1: Decimal) -> Decimal:
    if c1 <= D_SQRT2:
        return D_EA_FLOOR
    return (
        cbrt_dec(Decimal(2) / Decimal(9))
        * c1
        / cbrt_dec(c1 - Decimal(2) * D_SQRT2 / Decimal(3))
    )


def solve_batch_regime1_dec(lam: Decimal) -> Decimal:
    """Unique positive root of T^2 - lam^2 = (8/3) * sqrt(T) in 55-digit Decimal."""
    T = D_GNFS + Decimal("0.5") * lam
    eight_thirds = Decimal(8) / Decimal(3)
    for _ in range(35):
        sT = dec_sqrt(T)
        f = T * T - lam * lam - eight_thirds * sT
        df = Decimal(2) * T - Decimal(4) / (Decimal(3) * sT)
        T -= f / df
    return T


def coppersmith_plateau_exact() -> Tuple[Decimal, Decimal, Decimal]:
    """Exact Coppersmith (1993) single-polynomial shared-rational plateau."""
    u = (Decimal(2) + D_SQRT6) / Decimal(6)
    ba = cbrt_dec(u * u)
    c_per = Decimal(2) * ba
    lam_0 = Decimal(1) / (Decimal(3) * dec_sqrt(ba))
    two_eps = c_per + lam_0
    return c_per, two_eps, lam_0


def batch_gnfs_exact_float(lam: float) -> Tuple[float, float, float, float, float]:
    """Three-regime optimal total exponent T(lambda) for all lambda >= 0."""
    c_per_d, two_eps_d, lam0_d = coppersmith_plateau_exact()
    c_per_star = float(c_per_d)
    two_eps_star = float(two_eps_d)
    lam0_star = float(lam0_d)
    if lam >= lam0_star:
        ba = 0.5 * c_per_star
        return lam + c_per_star, 1.0 / math.sqrt(ba), ba, ba, 0.5 * two_eps_star

    lo, hi = C_GNFS - 1e-12, max(C_GNFS + 0.1, lam + c_per_star + 0.05)
    best = (1.0, 1.0, 1.0, 1.0)
    for _ in range(80):
        T = 0.5 * (lo + hi)
        if T <= lam + 1e-14:
            lo = T
            continue
        eps = 0.5 * T
        ba = 0.5 * (T - lam)
        if lam <= 1e-15:
            cands = [2.0 / math.sqrt(T)]
        else:
            d_join = 1.0 / (3.0 * lam * ba)
            d_A = 2.0 / math.sqrt(T)
            d_B = math.sqrt(2.0 / T)
            cands = [min(d_A, d_join), max(d_B, d_join), d_join]
        best_slack = -1e9
        best_d = 1.0
        for d in cands:
            if d <= 0:
                continue
            r_drop = max(lam, 1.0 / (3.0 * d * ba))
            alg_drop = (1.0 / d + d * eps) / (3.0 * ba)
            sl = T - r_drop - alg_drop - ba
            if sl > best_slack:
                best_slack = sl
                best_d = d
        if best_slack >= 0.0:
            hi = T
            br = min(ba, 1.0 / (3.0 * best_d * lam)) if lam > 1e-15 else ba
            best = (best_d, br, ba, eps)
        else:
            lo = T
    return hi, best[0], best[1], best[2], best[3]


def M_ind_exact_dec(c1: Decimal) -> Tuple[Decimal, Decimal]:
    """
    Exact independent-GNFS hybrid exponent M_ind(c_1):
      - M_0(c_1) at theta* = 0 for c_1 >= c_ind = 17*sqrt(2)/16;
      - Unique positive root of M^3 - (64/57)^{1/3}*M^2 - (2/57)*c_1^2 = 0
        at theta* = 3/19 for 0 <= c_1 < c_ind.
    """
    if c1 >= D_C_IND:
        return M0_dec(c1), Decimal(0)
    if c1 == 0:
        return D_HYBRID_GNFS, D_TH_IND
    a = D_HYBRID_GNFS
    b = Decimal(2) * c1 * c1 / Decimal(57)
    M = a + b / (a * a)
    for _ in range(35):
        f = M * M * M - a * M * M - b
        df = Decimal(3) * M * M - Decimal(2) * a * M
        M -= f / df
    return M, D_TH_IND


def M_batch_exact_dec(c1: Decimal) -> Tuple[Decimal, Decimal, Decimal]:
    """
    Exact shared-rational batch-GNFS hybrid exponent M*(c_1) in 55-digit Decimal.
    For 0 < c_1 < c_batch, optimal theta in (3/19, (9 - 4*sqrt(3))/11) satisfies:
      M^3 - A(theta)*M^2 - (2/9)*c_1^2*theta = 0   (where A(theta) = ((4/3)*(1-theta))^{1/3})
      and M^2 - (M - A(theta))^2 = (8/3)*sqrt(theta * M)   (Regime I).
    """
    if c1 >= D_C_BATCH:
        return M0_dec(c1), Decimal(0), Decimal(0)
    if c1 == 0:
        return D_HYBRID_GNFS, D_TH_IND, Decimal(0)

    eight_thirds = Decimal(8) / Decimal(3)
    four_thirds = Decimal(4) / Decimal(3)
    two_ninths_c1sq = Decimal(2) * c1 * c1 / Decimal(9)

    def eval_at_theta(th: Decimal) -> Tuple[Decimal, Decimal, Decimal]:
        A = cbrt_dec(four_thirds * (Decimal(1) - th))
        b = two_ninths_c1sq * th
        M = A + b / (A * A)
        for _ in range(30):
            f = M * M * M - A * M * M - b
            df = Decimal(3) * M * M - Decimal(2) * A * M
            M -= f / df
        kap = M - A
        diff = (M * M - kap * kap) - eight_thirds * dec_sqrt(th * M)
        return diff, M, kap / cbrt_dec(th)

    lo, hi = D_TH_IND, D_TH_BATCH
    for _ in range(170):
        mid = Decimal("0.5") * (lo + hi)
        diff, _, _ = eval_at_theta(mid)
        if diff > 0:
            lo = mid
        else:
            hi = mid
    th_star = Decimal("0.5") * (lo + hi)
    _, M_star, lam_star = eval_at_theta(th_star)
    assert lam_star < D_LAM_CRIT
    return M_star, th_star, lam_star


def golden_section_min(fn, a: float, b: float, iters: int = 90) -> Tuple[float, float]:
    gr = 0.5 * (math.sqrt(5.0) - 1.0)
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = fn(c), fn(d)
    for _ in range(iters):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = fn(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = fn(d)
    x = 0.5 * (a + b)
    return fn(x), x


def numerical_M_hybrid_check(c1: float, use_batch: bool) -> float:
    """Grid-free continuous variational cross-check using golden-section search over theta."""
    if c1 <= 1e-12:
        return float(D_HYBRID_GNFS)
    m0 = float(M0_dec(Decimal(str(c1))))

    def max_stage_cost(M: float, th: float) -> float:
        beta2 = 1.5 * M * M / (c1 * c1)
        if th <= 0.0:
            b1 = min(beta2, (3.0 / 4.0) ** (1.0 / 3.0))
            s1 = math.sqrt(4.0 * b1 / 3.0)
            m1 = 1.0 / (3.0 * b1) + (2.0 / 3.0) * s1
            return C_EA_FLOOR if m1 < s1 else m1
        kap = th / (3.0 * beta2)
        b1_unc = ((3.0 / 4.0) ** (1.0 / 3.0)) * ((1.0 - th) ** (2.0 / 3.0))
        b1 = min(beta2, b1_unc)
        s1 = math.sqrt(4.0 * b1 / 3.0)
        m1 = (1.0 - th) / (3.0 * b1) + (2.0 / 3.0) * s1
        if m1 < s1:
            m1 = ((4.0 / 3.0) * (1.0 - th)) ** (1.0 / 3.0)
        stage1 = kap + m1
        if use_batch:
            lam = kap / (th ** (1.0 / 3.0))
            stage2 = (th ** (1.0 / 3.0)) * batch_gnfs_exact_float(lam)[0]
        else:
            stage2 = kap + C_GNFS * (th ** (1.0 / 3.0))
        return max(stage1, stage2)

    lo, hi = float(D_HYBRID_GNFS), m0
    for _ in range(65):
        mid = 0.5 * (lo + hi)
        beta2 = 1.5 * mid * mid / (c1 * c1)
        s2_m = math.sqrt(4.0 * beta2 / 3.0)
        th_kink = max(0.0, 1.0 - 0.75 * (s2_m ** 3))
        val_0 = max_stage_cost(mid, 0.0)
        val_int, _ = golden_section_min(lambda t: max_stage_cost(mid, t), th_kink, 0.35)
        if min(val_0, val_int) <= mid + 1e-15:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def main():
    print("=" * 96)
    print("VARIATIONAL CONSTANTS, RADICAL THRESHOLDS, BATCH-GNFS LAW, AND CLASS-GROUP SCALING")
    print("=" * 96)

    # 1. Exact 50-digit algebraic assertions
    m_gnfs, th_gnfs, b1_gnfs = M_hybrid_floor_dec(D_GNFS)
    m_cop, th_cop, b1_cop = M_hybrid_floor_dec(D_COP)
    m_snfs, th_snfs, _ = M_hybrid_floor_dec(D_SNFS)
    assert abs(th_gnfs - D_TH_IND) < Decimal("1e-48")
    assert abs(m_gnfs - D_HYBRID_GNFS) < Decimal("1e-48")
    assert abs(th_snfs - Decimal(3) / Decimal(11)) < Decimal("1e-48")
    assert abs(m_snfs - cbrt_dec(Decimal(32) / Decimal(33))) < Decimal("1e-48")

    # Verify exact radical lambda_crit = (sqrt(7)/18)^{2/3} and T(lambda_crit) = 7*lambda_crit
    res_crit = D_T_CRIT ** 2 - D_LAM_CRIT ** 2 - (Decimal(8) / Decimal(3)) * dec_sqrt(D_T_CRIT)
    join_crit = dec_sqrt(D_T_CRIT) - Decimal(3) * D_LAM_CRIT * (D_T_CRIT - D_LAM_CRIT)
    assert abs(res_crit) < Decimal("1e-48")
    assert abs(join_crit) < Decimal("1e-48")

    # Verify exact radical c_ind = 17*sqrt(2)/16 (theta_onset = 3/19)
    m0_cind = M0_dec(D_C_IND)
    cubic_res_cind = m0_cind ** 3 - D_HYBRID_GNFS * (m0_cind ** 2) - (Decimal(2) / Decimal(57)) * (D_C_IND ** 2)
    assert abs(cubic_res_cind) < Decimal("1e-48")

    # Verify exact radical c_batch = sqrt(2)/2 + sqrt(6)/3 (theta_onset = (9 - 4*sqrt(3))/11)
    m0_cbatch = M0_dec(D_C_BATCH)
    beta2_cbatch = Decimal(3) * (m0_cbatch ** 2) / (Decimal(2) * (D_C_BATCH ** 2))
    lam_cbatch = (D_TH_BATCH ** (Decimal(2) / Decimal(3))) / (Decimal(3) * beta2_cbatch)
    T_cbatch = solve_batch_regime1_dec(lam_cbatch)
    assert abs(cbrt_dec(D_TH_BATCH) * T_cbatch - m0_cbatch) < Decimal("1e-48")
    assert abs(T_cbatch / lam_cbatch - (Decimal(7) + Decimal(4) * D_SQRT3)) < Decimal("1e-48")

    print("\n[1] EXACT ALGEBRAIC CONSTANTS AND RADICAL THRESHOLDS (50-DIGIT CERTIFIED):")
    print(f"    c_GNFS = (64/9)^(1/3)                     = {D_GNFS:.12f}")
    print(f"    c_Cop  = ((92 + 26*sqrt(13))^(1/3))/3     = {D_COP:.12f}")
    print(f"    Pure EA-ECM floor (4/3)^(1/3)             = {D_EA_FLOOR:.12f}")
    print(f"    Pure naive-ECM floor 3^(1/3)              = {D_NAIVE_FLOOR:.12f}")
    print(f"    Hybrid c_1 -> 0 (GNFS) (64/57)^(1/3)      = {m_gnfs:.12f}  (theta* = 3/19 = {th_gnfs:.12f})")
    print(f"    Hybrid c_1 -> 0 (Coppersmith MNFS)        = {m_cop:.12f}  (theta* = {th_cop:.12f})")
    print(f"    c_ind   = 17*sqrt(2)/16                   = {D_C_IND:.12f}  (theta_onset = 3/19 = {D_TH_IND:.12f})")
    print(f"    c_batch = sqrt(2)/2 + sqrt(6)/3           = {D_C_BATCH:.12f}  (theta_onset = (9-4*sqrt(3))/11 = {D_TH_BATCH:.12f})")
    print(f"    lambda_crit = (sqrt(7)/18)^(2/3)          = {D_LAM_CRIT:.12f}  (T(lambda_crit) = 7*lambda_crit = {D_T_CRIT:.12f})")

    # 2. Shared-Rational Batch-GNFS Three-Regime Law
    c_per_d, two_eps_d, lam0_d = coppersmith_plateau_exact()
    print("\n[2] THREE-REGIME SHARED-RATIONAL BATCH-GNFS LAW (THEOREM 2):")
    print(f"    b_a* = ((2 + sqrt(6))/6)^(2/3)            = {c_per_d / Decimal(2):.12f}")
    print(f"    c_per* = 2*b_a*                           = {c_per_d:.12f}")
    print(f"    lambda_0 = 1/(3*sqrt(b_a*))               = {lam0_d:.12f}")
    print(f"    2*eps* = c_per* + lambda_0                = {two_eps_d:.12f}")
    print(f"\n    {'lambda':>8s} | {'Indep (lam+GNFS)':>16s} | {'Exact Batch T':>14s} | {'Per-Target T-lam':>16s} | {'Regime'}")
    print("    " + "-" * 80)
    for lam in [0.0, 0.05, 0.10, 0.15, float(D_LAM_CRIT), 0.30, 0.35, float(lam0_d), 0.50, 1.00]:
        T_ex, _, _, _, _ = batch_gnfs_exact_float(lam)
        if lam <= float(D_LAM_CRIT) + 1e-12:
            cf_val = float(solve_batch_regime1_dec(Decimal(str(lam))))
            assert abs(T_ex - cf_val) < 1e-10
            reg = "I: T^2 - lam^2 = (8/3)*sqrt(T)"
        elif lam < float(lam0_d) - 1e-12:
            reg = "II: delta = 1/(3*lam*b_a)"
        else:
            assert abs((T_ex - lam) - float(c_per_d)) < 1e-10
            reg = "III: T = lam + c_per*"
        print(f"    {lam:8.5f} | {lam + C_GNFS:16.10f} | {T_ex:14.10f} | {T_ex - lam:16.10f} | {reg}")

    # 3. Master Complexity Table M*(c_1) (Table 2 & Corollary 1)
    print("\n[3] UNIFIED COMPLEXITY SPECTRUM M*(c_1) (THEOREM 1, COROLLARY 1, TABLE 2):")
    print(f"    {'Regime / Instantiation':36s} | {'c_1':>8s} | {'M_0 (th=0)':>11s} | {'Indep GNFS':>11s} | {'Batch M*':>11s} | {'Cl(Delta)':>10s}")
    print("    " + "-" * 98)
    rows = [
        ("Bulgaru (2026) formal theta", Decimal("10.2580")),
        ("Benchmark c_1 = 4", Decimal(4)),
        ("Benchmark c_1 = 2", Decimal(2)),
        ("Batch onset c_batch", D_C_BATCH),
        ("Indep onset c_ind", D_C_IND),
        ("ECM balance c_1 = sqrt(2)", D_SQRT2),
        ("Sub-sqrt(2) c_1 = 1", Decimal(1)),
        ("Sub-sqrt(2) c_1 = 0.5", Decimal("0.5")),
        ("Limit c_1 -> 0 (standard GNFS)", Decimal(0)),
    ]
    for label, c1_d in rows:
        m0_d = M0_dec(c1_d)
        mi_d, _ = M_ind_exact_dec(c1_d)
        mb_d, _, _ = M_batch_exact_dec(c1_d)
        cl_d = mb_d * D_TWO_INV_CBRT
        # Cross-verify exact algebraic solvers against continuous golden-section optimizer
        if Decimal(0) < c1_d < Decimal(3):
            mi_num = numerical_M_hybrid_check(float(c1_d), use_batch=False)
            mb_num = numerical_M_hybrid_check(float(c1_d), use_batch=True)
            assert abs(float(mi_d) - mi_num) < 1e-11, f"Indep mismatch at {c1_d}: {mi_d} vs {mi_num}"
            assert abs(float(mb_d) - mb_num) < 1e-11, f"Batch mismatch at {c1_d}: {mb_d} vs {mb_num}"
        print(f"    {label:36s} | {float(c1_d):8.4f} | {float(m0_d):11.6f} | {float(mi_d):11.6f} | {float(mb_d):11.6f} | {float(cl_d):10.6f}")
    print(f"    {'Limit c_1 -> 0 (Coppersmith MNFS)':36s} | {0.0:8.4f} | {float(D_EA_FLOOR):11.6f} | {float(m_cop):11.6f} | {float(m_cop):11.6f} | {float(m_cop * D_TWO_INV_CBRT):10.6f}")

    # 4. Class Group Cl(Delta) and Intrinsic-gamma SNFS-Divisor Law
    print("\n[4] CLASS GROUP Cl(Delta) CONSTANTS AND INTRINSIC-gamma LAW:")
    print(f"    2^(-1/3) scaling factor                   = {D_TWO_INV_CBRT:.12f}")
    print(f"    Known factored h, Bulgaru (c_1 = 10.258)  = {M0_dec(Decimal('10.2580')) * D_TWO_INV_CBRT:.12f}")
    print(f"    Known factored h, EA-ECM floor            = {D_EA_FLOOR * D_TWO_INV_CBRT:.12f}")
    print(f"    Known factored h, c_1 -> 0 (32/57)^(1/3)  = {m_gnfs * D_TWO_INV_CBRT:.12f}")
    print(f"    Known unfactored h, GNFS (32/9)^(1/3)     = {D_SNFS:.12f}")
    for num, den in [(1, 1), (9, 8), (3, 2), (2, 1)]:
        gam = Decimal(num) / Decimal(den)
        cf = cbrt_dec(Decimal(32) * gam / Decimal(9))
        ms, ths, _ = M_hybrid_floor_dec(cf)
        if (num, den) == (9, 8):
            assert abs(ms - Decimal(1)) < Decimal("1e-48")
        print(f"    gamma = {num}/{den:<2d} -> M*(gamma) = {ms:.12f}, theta*(gamma) = {ths:.12f}")

    print("\nAll variational and algebraic assertions verified (exit 0).")


if __name__ == "__main__":
    main()
