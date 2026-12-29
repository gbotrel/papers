# Subexponential Subgroup Diffie--Hellman in Finite Fields

**Author:** Gautam Botrel (`gautam.botrel@zclair.io`)

This repository contains the self-contained LaTeX manuscript, compiled PDF, and standalone verification suite for *Subexponential Subgroup Diffie--Hellman in Finite Fields*.

## Known Issues

- **Engine 1:** Theorem 3.3 drops linear half-space indicators; proof incomplete.
- **Engine 2:** Section 5.1 sharp-box Poisson step fails; bypassed in code.

## Repository Layout

- `paper/main.tex` — Self-contained LaTeX manuscript (`11pt`, `1in` margins, BasicTeX `pdflatex` compatible, embedded bibliography).
- `paper/main.pdf` — Compiled PDF (21 pages; 0 errors, 0 warnings, 0 overfull/underfull boxes).
- `paper/abstract-eprint.txt` — MathJax-ready plain-text abstract for IACR ePrint.
- `code/verify_pure_fq_cdh_and_bt_sharing.py` — Pure-stdlib Python 3 verification of:
  1. Unconditional Gauss--Hankel--Circulant full rank ($G_r G_r^{(-)} = r \neq 0$ in $\mathbb{F}_q$, rank $r$ of $M = CJ$) across 4 authentic small pairing-friendly curves and 20 additional odd-prime pairs $(r, q)$.
  2. Ten live blind three-call pure-$\mathbb{F}_q$ formal-theta Subgroup-CDH recoveries $(g, g^a, g^b) \mapsto g^{ab}$ at $t = 2$ (unaveraged zero-dilation vs. Diamond averaging, $1.88\times$–$1.98\times$ $Q_0$-subtree FWHT sharing) and $t = 3$ (bivariate four-variable carry tree), multivariate $\Lambda \in \mu_r^d$ triangular-table $Q_0$ deformation on adversarial singular weights, and $8/8$ parallelogram separation-rank checks.
  3. Eleven bit-exact Balanced-Ternary Riemann Subset-Convolution leaf-sharing collapses ($L = 3^m \to R = 2^m = L^{\log_3 2}$, up to $81 \to 16$, $5.06\times$) for untwisted quadratic-phase CDH and unit-weight level-2 elliptic-curve Mumford theta functions, exact $m = 13$ linear-phase closure ($27 \to 16$), tightened arbitrary-weight bound $|\mathcal{B}| \le 3 L^{1/(2-\log_3 2)}$ across odd $L \in [1, 501]$, and column-sum obstructions on $M_3, M_5, M_9$.
- `code/verify_cyclotomic_crt_and_gt_atlas.py` — Pure-stdlib Python 3 verification of:
  1. Cyclotomic-CRT Euler product $\mathcal{C} = \prod_\ell (1 + (\ell - 1)^{-2}) = 2.826420\ldots$, Artin's constant $\mathcal{A}$, and greedy $\varphi(q-1)/2$ prime-selection scaling through $H = 2^{17}$ ($2.8311\times = -1.501\,\mathrm{b}$).
  2. Live blind four-dimensional Cyclotomic-CRT three-call Subgroup-CDH recoveries via trace-dual Lagrange interpolation in $\mathbb{Z}[\zeta_{q-1}]$ from $\varphi(q-1)/2$ primitive characters, alongside live falsifications of unweighted $L^2$-balls and drop-1 truncated CRT.
  3. Live falsification of structured $11^{d/2}$ block symmetry on dense finite-field CRT period matrices across 5 CRT primes.
  4. Explicit FMM-free finite-parameter $64$-bit word-operation evaluation across all 27 standardized pairing-friendly curves (`12/27` curves strictly below Cold STNFS, `11/12` below Pollard's $\rho$, `8/12` below target security).
- `code/verify_unavg_snf_and_euler.gp` — PARI/GP 2.19+ certification of authentic curve orders via `ellcard()`, congruence subgroup indices and `mfdim()` for $G_1^\pm(Y)$ versus $\Gamma_0(Y^2)$ ($Y \in \{3, 5, 7, 11\}$), $8/8$ Smith Normal Form certifications of $D_{\min}^{\mathrm{unavg},(Y')} = 1$ versus $D_{\min}^{\mathrm{diam},(Y')} = (Y-1)/2$, $>15$-digit Euler product certification, and $150$-digit verification of genus-$2a$ absorbing-matrix Schur complement degeneracy ($a \in \{3, 4, 6\}$).

## Reproducibility Commands

### 1. Run all three verification scripts

```bash
PYTHONDONTWRITEBYTECODE=1 python3 code/verify_pure_fq_cdh_and_bt_sharing.py
PYTHONDONTWRITEBYTECODE=1 python3 code/verify_cyclotomic_crt_and_gt_atlas.py
gp -q code/verify_unavg_snf_and_euler.gp
```

### 2. Compile `paper/main.pdf`

```bash
cd paper && /Library/TeX/texbin/pdflatex main.tex && /Library/TeX/texbin/pdflatex main.tex && /Library/TeX/texbin/pdflatex main.tex
```
