# Cryptography & Computational Number Theory Papers

**Author:** Gautam Botrel (`gautam.botrel@zclair.io`)

Preprints, LaTeX sources, and standalone verification suites.

> **Warning:** These are **not peer-reviewed papers**. They are unreviewed research preprints and may contain errors, unproved steps, or gaps.

---

## Known Issues

- [`subgroup-cdh/`](subgroup-cdh/README.md#known-issues) — Issues with Engine 1 and Engine 2.

---

## Papers

| Paper | Folder | Links |
|---|---|---|
| **A General Cube-Root Discrete Logarithm Attack on Pairing-Based Cryptography** | [`orbit-batch/`](orbit-batch/) | [**ePrint 2026/3546**](https://eprint.iacr.org/2026/3546) · [PDF](orbit-batch/paper/orbit-batch.pdf) · [Abstract](orbit-batch/paper/abstract-eprint.txt) · [LaTeX](orbit-batch/paper/main.tex) · [Code](orbit-batch/scripts/) |
| **Uniform $L[1/3]$ Reductions from Discrete Logarithms to Diffie–Hellman** | [`cdh-to-dlp/`](cdh-to-dlp/) | *ePrint pending* · [PDF](cdh-to-dlp/paper/main.pdf) · [Abstract](cdh-to-dlp/paper/abstract-eprint.txt) · [LaTeX](cdh-to-dlp/paper/main.tex) · [Code](cdh-to-dlp/code/) |
| **Subexponential Subgroup Diffie–Hellman in Finite Fields** | [`subgroup-cdh/`](subgroup-cdh/) | *ePrint pending* · [PDF](subgroup-cdh/paper/main.pdf) · [Abstract](subgroup-cdh/paper/abstract-eprint.txt) · [LaTeX](subgroup-cdh/paper/main.tex) · [Code](subgroup-cdh/code/) |

---

## Key Results

- **Cube-Root Pairing Target-Group DLP ([`orbit-batch/`](orbit-batch/), [ePrint 2026/3546](https://eprint.iacr.org/2026/3546))**  
  Unconditional $\widetilde{O}(r^{1/3})$ time and storage algorithm (and $\widetilde{O}(r^{1/4})$ online from $\widetilde{O}(r^{1/2})$ preprocessing) for plain discrete logarithms in prime-order-$r$ finite-field subgroups and pairing target groups whenever $r - 1$ admits a suitable divisor.  
  *Key insight:* Field addition compresses multiplicative cosets into Frobenius-invariant Gaussian periods that evaluate in amortized $\widetilde{O}(1)$ operations per point via a single rational generating function.

- **Uniform $L[1/3]$ Reductions from Discrete Logarithms to Diffie–Hellman ([`cdh-to-dlp/`](cdh-to-dlp/))**  
  Under standard Hasse-interval smoothness and factoring heuristics, lowers uniform (advice-free) reductions from Discrete Logarithms to a Diffie–Hellman oracle in prime-order groups from Maurer–Wolf's $L_r[1/2]$ to $L_r[1/3]$.  
  *Key insight:* Pure-characteristic-$r$ $L[1/2]$ elliptic-curve DLP circuits execute blindly inside black-box group exponents $g^a$, allowing auxiliary curves over $\mathbb{F}_r$ to be much rougher ($L_r[2/3]$-smooth) and faster to find.

- **Subexponential Subgroup Diffie–Hellman in Finite Fields ([`subgroup-cdh/`](subgroup-cdh/))**  
  Lowers ambient-independent Subgroup-CDH (and, via [`cdh-to-dlp/`](cdh-to-dlp/), Subgroup-DLP) in $\mu_r \subset \mathbb{F}_q^\times$ from exponential $O(\sqrt{r})$ to subexponential $L_r[1/2]$ governed solely by $r$ rather than $q$, in $r^{o(1)}$ memory and with no divisor assumptions on $r - 1$.  
  *Key insight:* Ambient field addition turns quadratic-exponent subgroup sums into Gauss sums that isolate $g^{ab}$ in one evaluation—showing that raising the embedding degree $k$ against Special TNFS still leaves an $L_r[1/2]$ subgroup ceiling.

---

## License

Copyright © 2026 Gautam Botrel. Licensed under [CC BY 4.0](LICENSE).
