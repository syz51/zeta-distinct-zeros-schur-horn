# Distinct Zeros and Multiplicity Tails of $\zeta(s)$ via Extended Cubic Schur–Horn Majorization

[![Verification](https://github.com/syz51/zeta-distinct-zeros-schur-horn/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/zeta-distinct-zeros-schur-horn/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24657737.svg)](https://doi.org/10.5281/zenodo.24657737)
[![Hexagon](https://img.shields.io/badge/Hexagon-2612.03120-0969da.svg)](https://hexagonmath.org/2612.03120)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/zeta-distinct-zeros-schur-horn.pdf)** · **Hexagon:** [hexagon:2612.03120](https://hexagonmath.org/2612.03120) · [Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.24657737) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, Lean 4 formalization (`leanprover/lean4:v4.36.0` with Mathlib, 8 original Lean files and 0 ported third-party Lean files, verified across five independent Lean kernels in three programming languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/Statement.lean`](lean/Statement.lean)), and 60-digit FLINT / SymPy verification suite for *A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of* $\zeta(s)$ *via Extended Cubic Schur–Horn Majorization*.

## Main results

Assuming the Riemann Hypothesis (RH), using a single three-term even rational quartic window on $\left[-\frac{1}{2}, \frac{1}{2}\right]$,

$$\psi(s) = \frac{12}{1069}\bigl(100 - 149 s^2 + 120 s^4\bigr),$$

whose second- and third-trace moments $M_2(\psi) = \frac{584322118}{439962985}$ and $M_3(\psi) = \frac{12050710340847}{6114165602545}$ are evaluated symbolically with zero numerical quadrature:

### Theorem 1.1 — Distinct zeros under RH

Combined with Yuanda Xu's conditional simple-zero lower bound $p_1 = 0.7127406684$ (`arXiv:2611.34546v3`, Theorem 1) at $t = \frac{1031}{18000}$,

$$\liminf_{T \to \infty} \frac{N_d(T)}{N(T)} \ge 0.85492571$$

(exact rational value `0.854925717465...`, improving upon Xu's Theorem 2 bound `0.8536823046` by `+0.00124341...` and sitting within `1.9e-9` of the smooth-window variational ceiling `0.8549257193...`).

### Theorem 1.2 — Sharpness and optimality

- **Exact cycle parity-cliff bandwidth law (Theorem 1.2(i)):** For every integer $n \ge 2$ and real $a \ge 0$, $`\sup_{s \in [-a,a]^n} \sum_{j=1}^n \lvert s_j - s_{j+1}\rvert = 4\lfloor n/2 \rfloor a`$, forcing $a \le \frac{1}{2\lfloor n/2 \rfloor}$ inside Rudnick–Sarnak's $`\sum_{j=1}^n \lvert \xi_j \rvert < 2`$ support zone. Thus $n = 3$ is the unique free bandwidth upgrade from $n = 2$ ($`a \le \frac{1}{2}`$), while $n = 4$ collapses abruptly to $a \le \frac{1}{4}$ (where, as noted in Remark 5.1, Cauchy–Schwarz and classical Hölder's inequality force $\liminf \frac{1}{N(2T)-N(T)}\mathrm{Tr}(H(\psi)^4) \ge M_2(\psi)^3 > 8$, far above the cubic extremal's fourth moment $\approx 3.276$).
- **Zero-duality-gap Strassen optimality (Theorem 1.2(ii)):** For every $t \in [\frac{1}{18}, \frac{1}{6}]$ and real weights $(\nu_1, \nu_2, \nu_3)$, the extended cubic Schur–Horn bound attains exact equality on the induced moments of the four-point eigenvalue spectrum $`\{0, x_0(t), 2, 3\}`$; for Theorem 1.1's quartic moments at $t^{\ast} \approx 0.05728019$, strictly positive weights $\nu_2^{\ast}, \nu_3^{\ast} > 0$ achieve zero duality gap against the full Strassen majorization LP.

### Theorem 1.3 — Zero-mollifier multiplicity tails under RH

On the same quartic window $\psi$ with zero mollifiers (with the optimal parameter $x_0^{\ast}$ reproducing Cantelli's classical one-sided Chebyshev inequality on the size-biased eigenvalue law, Remark 6.2):

- Pure triple-correlation simple zeros ($`k = 2`$, $`x_0 = \frac{51}{50}`$): $\liminf_{T\to\infty} \frac{N_s(T)}{N(T)} \ge 0.685556$ (surpassing Montgomery's $\frac{2}{3}$, Cheer–Goldston's $0.6727$, and Chirre–Gonçalves–de Laat's pair-correlation SDP bound $0.6792$ without mollifiers).
- Multiplicity $m \ge 3$ tail ($`k = 3`$, $`x_0 = \frac{301}{250}`$): $`\limsup_{T\to\infty} \frac{1}{N(T)}\sum_{m_\rho \ge 3} m_\rho \le 0.068967`$ (`2.37x` tighter than optimal bandlimited $`\lvert \alpha \rvert \le 1`$ pair correlation, and `2.32x` tighter than Chirre–Gonçalves–de Laat's SDP pair-correlation bound `0.1604`) and $\limsup_{T\to\infty} \frac{N_{\ge 3}(T)}{N(T)} \le 0.022989$.
- Multiplicity $m \ge 4$ tail ($`k = 4`$, $`x_0 = \frac{1251}{1000}`$): $`\limsup_{T\to\infty} \frac{1}{N(T)}\sum_{m_\rho \ge 4} m_\rho \le 0.028187`$ and $\limsup_{T\to\infty} \frac{N_{\ge 4}(T)}{N(T)} \le 0.007047$.

## Repository layout

- [`paper/zeta-distinct-zeros-schur-horn.pdf`](paper/zeta-distinct-zeros-schur-horn.pdf) — compiled manuscript PDF (built from [`paper/zeta-distinct-zeros-schur-horn.tex`](paper/zeta-distinct-zeros-schur-horn.tex) and [`paper/references.bib`](paper/references.bib) in CI).
- [`REFERENCES.md`](REFERENCES.md) — primary-source bibliographic audit log.
- [`lean/Headline.lean`](lean/Headline.lean) — standalone inline-typed Table-A showcase of all 7 original theorems plus concrete non-vacuity `example` witnesses.
- [`lean/Statement.lean`](lean/Statement.lean) & [`lean/comparator.json`](lean/comparator.json) — proof-free comparator specification of the 7 original Table-A theorems (`"enable_nanoda": true`, standard axioms only).
- [`lean/INDEX.md`](lean/INDEX.md) — two-table manuscript-to-Lean map strictly separating **Table A** (7 comparator-verified original theorems) from **Table B** (3 classical prerequisites formalized for completeness).
- [`lean/DEPARTURES.md`](lean/DEPARTURES.md) — explicit formal-to-paper scope and modeling boundary audit (`Bucket B = 0`).
- [`lean/README.md`](lean/README.md) — plain-prose guide to the Lean 4 formalization and local verification commands.
- [`lean/DistinctZeros/Defs.lean`](lean/DistinctZeros/Defs.lean), [`lean/DistinctZeros/SpectralZeroBounds.lean`](lean/DistinctZeros/SpectralZeroBounds.lean), [`lean/DistinctZeros/HermitianSpectral.lean`](lean/DistinctZeros/HermitianSpectral.lean), [`lean/Solution.lean`](lean/Solution.lean), and [`lean/DistinctZeros/VerifyAxioms.lean`](lean/DistinctZeros/VerifyAxioms.lean) — original zero-`sorry` Lean 4 proof modules (8 original `.lean` files total under `lean/`, 0 ported third-party Lean files).
- [`scripts/verify_flint.py`](scripts/verify_flint.py) — independent 60-digit FLINT ball-arithmetic and exact SymPy verification of every numerical constant and comparison row in the paper.
- [`scripts/check_axioms.py`](scripts/check_axioms.py) — offline local helper checking exact kernel type equality (`Statement` vs. `Solution`) and `#print axioms` (never used in CI's TCB).
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) & [`.github/workflows/verify-paper-flint.yml`](.github/workflows/verify-paper-flint.yml) — path-filtered 5-kernel / 3-language Lean 4 CI (`lake comparator` + `nanoda_bin`, `con-ron`, `con-leche`, `lake build --wfail` + `leanchecker` / `leanchecker-paranoid` + `lean4lean`) and FLINT / Tectonic PDF CI.

## What is and is not formalized

- **Formalized in Lean 4 (7 original comparator-verified Table-A theorems + 3 Table-B classical completeness theorems):** All algebraic, convexity, complex Hermitian PSD spectral / Schur–Horn (`H : Matrix n n ℂ`), general $n$ parity-cliff, Strassen primal–dual optimality and quartic primal positivity, and exact `intervalIntegral` moment-evaluation results, plus the three classical Table-B prerequisites (Hölder trace bound, Cantelli 1910/1928 closed-form minimizer, Gini 1912 symmetry step). Zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`, checked across five independent Lean kernels in three languages.
- **Not formalized in Lean 4 (proved analytically in the manuscript or cited from primary literature):** The Riemann Hypothesis itself, the counting functions $N(T), N_s(T), N_d(T), N_{\ge k}(T)$, the analytic trace asymptotics $\frac{1}{N}\mathrm{Tr}(H^n) \to M_n(\psi)$ ($`n = 2, 3`$) via Montgomery (1973), Hejhal (1994), and Rudnick–Sarnak (1996) (Section 3), and Yuanda Xu's conditional simple-zero lower bound $p_1 = 0.7127406684$ (`arXiv:2611.34546v3`, Theorem 1 & Lemma 2.1). See [`lean/DEPARTURES.md`](lean/DEPARTURES.md) for the complete boundary audit.

## Verification

### Lean 4 (local replay)

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker DistinctZeros
lake env leanchecker Solution
lake env leanchecker Headline
cd ..
uv run --project scripts python scripts/check_axioms.py
```

Full 5-kernel, 3-language verification (`lake comparator` + Rust `nanoda_bin`, Rust `con-ron`, Lean `con-leche`, C++ `leanchecker`/`leanchecker-paranoid`, and Lean `lean4lean`) runs automatically in [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

### 60-digit FLINT and SymPy verification

```bash
cd scripts
uv run python verify_flint.py
```

### Compiling the manuscript

```bash
cd paper
tectonic -X compile zeta-distinct-zeros-schur-horn.tex --keep-intermediates
```

## Acknowledgments and transparency disclosure

I am an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and take sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. I did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness of the algebraic, convex-analytic, spectral majorization, parity-cliff, Strassen-optimality, and exact polynomial-integral components rests on end-to-end machine checking directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in [`lean/Headline.lean`](lean/Headline.lean) and [`lean/Statement.lean`](lean/Statement.lean), while the analytic number theory inputs are documented explicitly in [`lean/DEPARTURES.md`](lean/DEPARTURES.md).

## License and citation

- Code, Lean 4 formalization, and verification scripts (8 original `.lean` files, 0 ported third-party Lean files; depends only on upstream Lean 4 and Mathlib): **MIT License** ([`LICENSE`](LICENSE)).
- Manuscript text (`paper/`): **CC-BY-4.0** ([`LICENSE`](LICENSE)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
