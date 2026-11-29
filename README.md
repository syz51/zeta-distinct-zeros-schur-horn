# Distinct Zeros and Multiplicity Tails of $\zeta(s)$ via Extended Cubic Schur–Horn Majorization

[![Verification](https://github.com/syz51/zeta-distinct-zeros-schur-horn/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/zeta-distinct-zeros-schur-horn/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24657737.svg)](https://doi.org/10.5281/zenodo.24657737)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

This repository contains the manuscript, Lean 4 formalization (`leanprover/lean4:v4.33.1`, with Mathlib), and 60-digit FLINT / SymPy verification scripts for:

> **Yizhe Sun** ([ORCID](https://orcid.org/0009-0005-6505-5461)), *A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of* $\zeta(s)$ *via Extended Cubic Schur–Horn Majorization* (2026).

## Main results

Assuming the Riemann Hypothesis (RH), using a single three-term even rational quartic window on $\left[-\frac{1}{2}, \frac{1}{2}\right]$,

$$\psi(s) = \frac{12}{1069}\bigl(100 - 149 s^2 + 120 s^4\bigr),$$

whose second- and third-trace moments $M_2(\psi) = \frac{584322118}{439962985}$ and $M_3(\psi) = \frac{12050710340847}{6114165602545}$ are evaluated symbolically with zero numerical quadrature:

1. **Theorem 1.1 (Distinct zeros under RH):** Combined with Yuanda Xu's conditional simple-zero lower bound $p_1 = 0.7127406684$ (`arXiv:2611.34546v1`, Theorem 1) at $t = \frac{1031}{18000}$,
   $$\liminf_{T \to \infty} \frac{N_d(T)}{N(T)} \;\ge\; 0.85492571$$
   (exact rational value `0.854925717465...`, improving upon Xu's Theorem 2 bound `0.8536823046` by `+0.00124341...` and sitting within `1.9e-9` of the smooth-window variational ceiling `0.8549257193...`).
2. **Theorem 1.2 (Sharpness and optimality):**
   - *Exact* $`n`$-*cycle parity-cliff bandwidth law:* $\sup_{s \in [-a,a]^n} \sum_{j=1}^n \lvert s_j - s_{j+1}\rvert = 4\lfloor n/2 \rfloor a$, forcing $a \le \frac{1}{2\lfloor n/2 \rfloor}$ inside Rudnick–Sarnak's $\sum \lvert \xi_j\rvert < 2$ support zone. Thus $n = 3$ is the unique free bandwidth upgrade from $n = 2$ ($a \le \frac{1}{2}$), while $n = 4$ drops to $a \le \frac{1}{4}$ where (under RH, for every smooth even probability density $\psi$ supported in $[-\frac{1}{4}, \frac{1}{4}]$) Hölder's inequality forces $\liminf \frac{1}{N(2T)-N(T)}\mathrm{Tr}(H(\psi)^4) \ge M_2(\psi)^3 > 8$, far above the cubic extremal's eigenvalue fourth moment $\approx 3.276$ (and multiplicity fourth moment $\approx 3.176$).
   - *Zero-duality-gap Strassen optimality:* For every $t \in [\frac{1}{18}, \frac{1}{6}]$ and nonnegative weights $(\nu_1, \nu_2, \nu_3)$, the cubic Schur–Horn bound attains exact equality on the induced moments of the 4-point eigenvalue spectrum $\{0, x_0(t), 2, 3\}$; for Theorem 1.1's quartic moments at $t^{\ast} \approx 0.05728019$, strictly positive weights $\nu_2^{\ast}, \nu_3^{\ast} > 0$ achieve zero duality gap against the full Strassen majorization LP.
3. **Theorem 1.3 (Zero-mollifier $m \ge k$ multiplicity tails under RH):** On the same quartic window $\psi$ with zero mollifiers:
   - Pure $n = 3$ simple zeros ($k = 2$): $\liminf_{T\to\infty} \frac{N_s(T)}{N(T)} \ge 0.685556$ (surpassing Montgomery's $\frac{2}{3}$, Cheer–Goldston's $0.6727$, and Chirre–Gonçalves–de Laat's pair-correlation SDP bound $0.6792$ without mollifiers).
   - Multiplicity $m \ge 3$ tail: $\limsup_{T\to\infty} \frac{1}{N(T)}\sum_{m_\rho \ge 3} m_\rho \le 0.068967$ (`2.37x` tighter than optimal bandlimited $|\alpha|\le 1$ pair correlation, and `2.32x` tighter than Chirre–Gonçalves–de Laat's SDP pair-correlation bound `0.1604`) and $\limsup_{T\to\infty} \frac{N_{\ge 3}(T)}{N(T)} \le 0.022989$.
   - Multiplicity $m \ge 4$ tail: $\limsup_{T\to\infty} \frac{1}{N(T)}\sum_{m_\rho \ge 4} m_\rho \le 0.028187$ and $\limsup_{T\to\infty} \frac{N_{\ge 4}(T)}{N(T)} \le 0.007047$.

## Repository layout

- [`paper/zeta-distinct-zeros-schur-horn.pdf`](paper/zeta-distinct-zeros-schur-horn.pdf) — compiled manuscript PDF (also built from [`paper/zeta-distinct-zeros-schur-horn.tex`](paper/zeta-distinct-zeros-schur-horn.tex) and [`paper/references.bib`](paper/references.bib) in CI).
- [`lean/README.md`](lean/README.md) — plain-prose guide to the Lean 4 formalization, theorem-by-theorem mapping to the paper, and exact boundaries.
- [`lean/Statement.lean`](lean/Statement.lean) — concise, proof-free specification of all 27 formalized theorem statements, paired with [`lean/comparator.json`](lean/comparator.json) (`"enable_nanoda": true`).
- [`lean/DistinctZeros/Defs.lean`](lean/DistinctZeros/Defs.lean) — the 5 core mathematical definitions.
- [`lean/DistinctZeros/SpectralZeroBounds.lean`](lean/DistinctZeros/SpectralZeroBounds.lean) — zero-`sorry` proofs of the convexity, Schur–Horn, quartic `intervalIntegral`, parity-cliff, Strassen, and multiplicity-tail theorems (21 theorems + 4 witnesses).
- [`lean/DistinctZeros/HermitianSpectral.lean`](lean/DistinctZeros/HermitianSpectral.lean) — complex Hermitian PSD spectral theorem (`Matrix.IsHermitian.spectral_theorem` on `H : Matrix n n ℂ`), finite-matrix Hölder bound `(Re Tr(H²))³ ≤ (Re Tr(H))² · Re Tr(H⁴)`, general $`n`$ parity-cliff sharpness, Proposition 6.2's closed-form minimizer, and positivity of $(\nu_2^{\ast}, \nu_3^{\ast})$ at $t^{\ast}$ on the quartic window (6 theorems + 1 matrix witness).
- [`lean/Solution.lean`](lean/Solution.lean) & [`lean/DistinctZeros/VerifyAxioms.lean`](lean/DistinctZeros/VerifyAxioms.lean) — verified solution entry point and `#print axioms` audit target.
- [`scripts/verify_flint.py`](scripts/verify_flint.py) — independent 60-digit FLINT ball-arithmetic and exact SymPy verification of every numerical constant and supplementary comparison row in the paper.
- [`scripts/check_axioms.py`](scripts/check_axioms.py) — local helper checking Lean kernel type-equality (`Statement` vs. `Solution`) and `#print axioms` for all 27 theorems in `lean/comparator.json` (in CI, this check is independently enforced by the unmodified upstream `leanprover/comparator` binary inside a `landrun` sandbox).
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — CI running unmodified upstream verification tools: `lake build --wfail`, `lake env leanchecker`, official `leanprover/comparator` (`landrun` + `lean4export` + Rust `nanoda_bin`), FLINT/SymPy certification, and Tectonic PDF compilation.

## What is and is not formalized

- **Formalized in Lean 4:** All 27 algebraic, convexity, complex Hermitian PSD spectral / Schur–Horn (`H : Matrix n n ℂ`), finite-matrix Hölder, Gini-symmetry, general $`n`$ parity-cliff, Strassen primal–dual optimality and quartic primal positivity, closed-form minimizer, and exact `intervalIntegral` moment-evaluation theorems (`lean/DistinctZeros/SpectralZeroBounds.lean` and `lean/DistinctZeros/HermitianSpectral.lean`). Zero `sorry`, zero custom axioms, independently checked by official upstream binaries: Lean 4 C++ kernel, `leanchecker`, `leanprover/comparator` (`landrun` sandbox + `lean4export`), and the independent Rust kernel `nanoda_bin`.
- **Not formalized in Lean 4 (proved analytically in `paper/zeta-distinct-zeros-schur-horn.pdf` or cited from primary literature):** Only the three deep analytic number theory inputs whose prerequisites do not yet exist in Mathlib: (1) the Riemann Hypothesis itself; (2) the asymptotic evaluation $\frac{1}{N}\mathrm{Tr}(H^n) \to M_n(\psi)$ ($n = 2, 3$) from Montgomery (1973), Hejhal (1994), and Rudnick–Sarnak (1996) (Section 3); and (3) Yuanda Xu's conditional simple-zero lower bound $p_1 = 0.7127406684$ (`arXiv:2611.34546v1`, Theorem 1 & Lemma 2.1). See [`lean/README.md`](lean/README.md) for the exact theorem-by-theorem boundary.

## Verification

### Lean 4 (4-layer multi-kernel check)

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker DistinctZeros.Defs DistinctZeros.SpectralZeroBounds DistinctZeros.HermitianSpectral Solution
cd ..
uv run --project scripts python scripts/check_axioms.py
```

Independent Rust kernel verification (`lean4export` + `ammkrn/nanoda_lib` at commit `90b9055`) runs automatically on every push in [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

### 60-digit FLINT and SymPy verification

```bash
cd scripts
uv run python verify_flint.py
```

### Compiling the manuscript

```bash
cd paper
tectonic -X compile zeta-distinct-zeros-schur-horn.tex
```

## AI-assisted research and verification disclosure

The human author (Yizhe Sun) conceived and directed the research program, designed the adversarial verification and formal-audit workflow, selected the publication scope, reviewed every proof step and citation, and assumes full scientific responsibility for the paper. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the primary mathematical derivations, wrote the Lean 4 formalization and Python/FLINT verification scripts, drafted the LaTeX manuscript, and conducted isolated adversarial referee audits. All Layer A claims are independently machine-checked by the Lean 4 kernel (`v4.33.1`), `leanchecker`, and the independent Rust kernel `nanoda_bin`.

## License and citation

- Code, Lean 4 formalization, and verification scripts: **MIT License** ([`LICENSE`](LICENSE)).
- Manuscript text (`paper/`): **CC-BY-4.0** ([`LICENSE`](LICENSE)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
