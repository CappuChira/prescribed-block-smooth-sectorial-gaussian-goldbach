# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Sectorial Gaussian Primes and Small-Imaginary-Part Goldbach*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothSectorialGaussianGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_sectorial_gaussian_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothSectorialGaussianGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Hecke Grossencharacter Asymptotic vs. Harman–Lewis Small-$b$ Sieve Split (R1)**: Verifies unique Fermat two-square decompositions for all `4,783` odd split primes $p \equiv 1 \pmod 4$ up to $H = 10^5$ (`0` primes $\equiv 3 \pmod 4$), checks all 5 landmark sectorial/small-$b$ regimes ($\beta \in \{0.500, 0.400, 1/3, 0.250, 0.119\}$, counts `3,215`, `2,226`, `1,102`, `465`, `113`), verifies Parseval $L^2$ scaling $\sum (\log p)^2 \asymp H^{1-\gamma}\log H$, and certifies exact $\eta_{\min}^{\mathrm{bin}} = 0.45/(1-\gamma)$ and $\eta_{\min}^{\mathrm{tern}} = 0.60/(1-\gamma)$ laws (sub-$\sqrt{X}$ binary iff $\gamma < 0.10$, Harman–Lewis wall $\eta_{\min}^{\mathrm{bin}} = 0.72698 > \frac{1}{2}$, $\eta_{\min}^{\mathrm{tern}} = 0.96931 < 1$).
2. **Angular Beurling–Selberg / Vaaler Harmonic Decoupling (R2)**: Certifies macroscopic sector $[\frac{\pi}{12}, \frac{\pi}{4}]$ capture ratio (`3,215 / 4,783 = 0.6722` vs. exact `2/3`), checks $4$-fold associate invariance $(i(a+bi))^4 = (a+bi)^4$, and verifies angular Fourier harmonic cancellation $\bigl|\sum_{p \le H} e(4k\theta_p)\bigr|$ across non-zero Grossencharacter frequencies $1 \le k \le 6$.
3. **Exact $2$-Adic Mod-4 Positivity & Parity Asymmetry (R3)**: Certifies strict positivity across all four mod-4 residue classes for binary smooth Goldbach on $200$-smooth $s \le 10^4$ (`[443630, 693935, 444444, 520960]`, even ratio `1.0018x`, odd ratio `1.3320x`) and verifies exact $2$-adic density conservation and monotone convergence $\frac{1}{2^{\alpha_1}-1} \to 1$ as $\alpha_1 \to 1^-$.
4. **Zero-Saddle-Shift VK Parseval Closure & Gaussian-Mod-4 Siegel Clearance (R4)**: Verifies unshifted VK margins (`75.70x` at $\log X = 10^{12}$, `652.08x` at $\log X = 10^{18}$), complete multiplicativity of $\mathbf{1}_{P^+(s)\le y}$ on $10{,}000$ pairs vs. non-multiplicativity of sectorial Gaussian norms, explicit $\chi_4 \pmod 4$ non-Siegel gap $L(1, \chi_4) = \pi/4$, unweighted unit-mean singular factors and $p_{\mathrm{clear}} = 3$ clearance, and `90` brute-force binary + ternary character-sum cases across $\alpha \in \{0.85, 0.95, 0.99\}$ and $p \in \{3, 5, 7, 11, 13\}$ (`max_ratio = 1.000000`).
5. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits 16 numerical constants, rational thresholds, $2$-adic ratios, and inequalities in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
6. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`70`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints in `paper/refs.bib`), and `0` raw PII hits across all 9 package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothSectorialGaussianGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
