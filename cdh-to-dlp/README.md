# Uniform $L[1/3]$ Reductions from Discrete Logarithms to Diffie--Hellman

**Author:** Gautam Botrel (`gautam.botrel@zclair.io`)

This repository contains the LaTeX manuscript, compiled PDF, and standalone verification suite for *Uniform $L[1/3]$ Reductions from Discrete Logarithms to Diffie--Hellman*.

## Summary

Under standard Hasse-interval smoothness and integer-factoring heuristics, we construct a uniform (without precomputed advice) subexponential $L_r[1/3]$ reduction from the Discrete Logarithm Problem (DLP) to the Computational Diffie--Hellman (CDH) problem in cyclic groups $G$ of prime order $r$. Whereas complex-analytic $L[1/2]$ elliptic-curve DLP solvers rely on archimedean rounding unavailable inside a black-box group element $g^a$, pure-characteristic-$r$ algebraic circuits execute directly in the exponent of $G$ via the CDH oracle, lifting the smoothness threshold of auxiliary Legendre curves over $\mathbb{F}_r$ from $L_r[1/2]$ to $L_r[2/3]$:
- Instantiating the framework with Bulgaru's unconditional pure-characteristic formal theta-doubling solver yields uniform complexity $L_r[1/3, M_0(c_1)]$ under Heuristics H1--H2 alone.
- Below the exact batch-factoring activation threshold $c_{\mathrm{batch}} = \frac{\sqrt{2}}{2} + \frac{\sqrt{6}}{3}$ (earlier than independent GNFS at $c_{\mathrm{ind}} = \frac{17\sqrt{2}}{16}$), continuous early-abort ECM combined with Coppersmith's shared-rational batch GNFS strictly improves upon the pure-ECM floor $(4/3)^{1/3}$, reaching $L_r[1/3, (64/57)^{1/3}]$ total time and $L_r[1/3, 0]$ CDH oracle queries as $c_1 \to 0$.
- In imaginary quadratic class groups $\mathrm{Cl}(\Delta)$ of known order, fixed-base ($e=1$) and variable-base Hensel-lifted ($e \ge 2$) subgroup CDH reductions achieve uniform complexity $L_{|\Delta|}[1/3]$.
- On prime-$k$ Brezing--Weng pairing-friendly primes $r = \Phi_{3k}(x_0)$ ($k \equiv 1 \pmod 3$), the fixed untwisted curve $E : y^2 = x^3 + 1$ over $\mathbb{F}_r$ satisfies $\#E(\mathbb{F}_r) = x_0^2(x_0^{k-1}-1)^2/(x_0^2+x_0+1)$, eliminating curve search altogether and compounding with rational-series orbit batching (IACR ePrint 2026/3546) on implicit cyclotomic Sylow steps.

## Repository Layout

- `paper/main.tex` — Self-contained LaTeX source (embedded bibliography, 11pt `article` format, 1-inch margins).
- `paper/main.pdf` — Compiled PDF.
- `paper/abstract-eprint.txt` — MathJax-ready plain-text abstract for IACR ePrint.
- `code/verify_variational_constants.py` — Pure-stdlib Python 3 (55-digit `Decimal` plus continuous golden-section cross-checks) certifying all variational constants, the exact algebraic thresholds $c_{\mathrm{ind}} = \frac{17\sqrt{2}}{16}$, $c_{\mathrm{batch}} = \frac{\sqrt{2}}{2} + \frac{\sqrt{6}}{3}$, and $\lambda_{\mathrm{crit}} = (\frac{\sqrt{7}}{18})^{2/3}$, the three-regime shared-rational batch-GNFS law, Table 2, class-group scaling, and the intrinsic-$\gamma$ SNFS-divisor law.
- `code/verify_live_bls12_381_cdh_to_dlp.py` — Pure-stdlib Python 3 exhaustive verification of the $2/q$ null-cone criterion ($q < 200$) and blind DLP-to-CDH / squaring-oracle recoveries on `BLS12(u=10)`, `BN(u=4)`, `64`-bit `BLS12(u=2^16)`, and standardized `255`-bit `BLS12-381` ($E_2$ and $E_5$ with CM eigenbasis splitting and shifted Weil pairing zero-CDH BSGS).
- `code/verify_bw_cm_and_scallop_cl.gp` — PARI/GP verification of the explicit untwisted $E : y^2 = x^3 + 1$ identity on `BW13` and `BW19` primes (`ellcard` certified), blind Algorithm 2 recoveries on five `BN`/`BLS12` subgroups $E(\mathbb{F}_p)[r]$, and blind class-group reductions in $\mathrm{Cl}(\mathbb{Z}[10007 i])$ and $\mathrm{Cl}(-2000543)$ ($13^2$ variable-base Hensel lift).

## Verification and Compilation

Run all three verification scripts:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 code/verify_variational_constants.py
PYTHONDONTWRITEBYTECODE=1 python3 code/verify_live_bls12_381_cdh_to_dlp.py
gp -q code/verify_bw_cm_and_scallop_cl.gp
```

Compile `paper/main.pdf`:

```bash
cd paper && /Library/TeX/texbin/pdflatex -interaction=nonstopmode -halt-on-error main.tex && /Library/TeX/texbin/pdflatex -interaction=nonstopmode -halt-on-error main.tex && /Library/TeX/texbin/pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
