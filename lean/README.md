# The Lean 4 Formalization and the Paper

This directory contains the Lean 4 formalization (`leanprover/lean4:v4.36.0`, with Mathlib pinned in `lakefile.toml` and `lake-manifest.json`; 8 original `.lean` files and 0 ported third-party Lean files) of the algebraic, convex-analytic, spectral-majorization, combinatorial, and exact-rational moment parts of *A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of* $\zeta(s)$ *via Extended Cubic Schur–Horn Majorization* ([`paper/zeta-distinct-zeros-schur-horn.pdf`](../paper/zeta-distinct-zeros-schur-horn.pdf)).

## File layout

- [`Headline.lean`](Headline.lean) — single-file, inline-typed Table-A showcase stating all 7 original theorems directly in standard Mathlib types (with the rational quartic window inlined) plus concrete non-vacuity `example` witnesses.
- [`Statement.lean`](Statement.lean) & [`comparator.json`](comparator.json) — proof-free comparator specification of the 7 original Table-A theorems (`"challenge_module": "Statement"`, `"solution_module": "Solution"`, `"enable_nanoda": true`, standard axioms only). `Statement` is intentionally excluded from `defaultTargets` so `lake build --wfail` builds only zero-`sorry` modules.
- [`INDEX.md`](INDEX.md) — strict two-table manuscript-to-Lean map separating **Table A** (7 original comparator-verified theorems) from **Table B** (3 classical prerequisites formalized for completeness).
- [`DEPARTURES.md`](DEPARTURES.md) — explicit formal-to-paper scope and modeling boundary audit (`Bucket B = 0`).
- [`DistinctZeros/Defs.lean`](DistinctZeros/Defs.lean) — the five pure mathematical definitions (`cubicMinorant`, `quarticWindow`, `cycleL1Aux`, `cycleL1`, `quadraticTangentMinorant`), with zero proofs.
- [`DistinctZeros/SpectralZeroBounds.lean`](DistinctZeros/SpectralZeroBounds.lean) — zero-`sorry` proofs of the doubly-stochastic majorization helpers, exact quartic `intervalIntegral` certificates (`quarticWindow_distinct_zeros_certificate`, `quarticWindow_multiplicity_tail_certificates`), `cycle_l1_parity_cliff_upper`, and Table-B `gini_cubic_symmetry_identity`, plus 4 non-vacuity `example` witnesses.
- [`DistinctZeros/HermitianSpectral.lean`](DistinctZeros/HermitianSpectral.lean) — zero-`sorry` proofs of the complex Hermitian PSD spectral theorems (`hermitian_psd_distinct_zeros_bound`, `hermitian_psd_multiplicity_tail_bound`), general $n$ parity-cliff sharpness (`cycle_l1_parity_cliff_sharp_all`), Strassen optimality and quartic primal positivity (`quarticWindow_strassen_primal_positive`), and Table-B classical prerequisites (`hermitian_psd_trace4_holder_bound`, `multiplicity_tail_closed_form_min`), plus a concrete $2 \times 2$ complex Hermitian PSD matrix witness.
- [`Solution.lean`](Solution.lean), [`DistinctZeros.lean`](DistinctZeros.lean), and [`DistinctZeros/VerifyAxioms.lean`](DistinctZeros/VerifyAxioms.lean) — top-level verified entry points and `#print axioms` audit target.

## Strict novelty separation

Following the two-table audit in [`INDEX.md`](INDEX.md):

- **Table A (7 original theorems in `Statement.lean`, `Headline.lean`, and `comparator.json`):**
  1. `hermitian_psd_distinct_zeros_bound` (Proposition 2.1): extended cubic Schur–Horn distinct-zero bound on arbitrary complex Hermitian PSD matrices `H : Matrix n n ℂ`.
  2. `quarticWindow_distinct_zeros_certificate` (Theorem 1.1): positivity, normalization, exact `intervalIntegral` moments $M_2(\psi)$ and $M_3(\psi)$, and distinct-zero bound $> 0.85492571$ at $t = \frac{1031}{18000}$.
  3. `cycle_l1_parity_cliff_upper` (Theorem 1.2(i) upper bound): exact cycle $\ell^1$ perimeter bound $`\le 4 \lfloor n/2 \rfloor a`$.
  4. `cycle_l1_parity_cliff_sharp_all` (Theorem 1.2(i) sharpness): alternating witness attaining $4 \lfloor n/2 \rfloor a$ for every $n \ge 2$ and $a \ge 0$.
  5. `quarticWindow_strassen_primal_positive` (Theorem 1.2(ii)): general $t \in [\frac{1}{18}, \frac{1}{6}]$ Strassen equality on $`\{0, x_0(t), 2, 3\}`$ plus strict positivity $\nu_2^{\ast}, \nu_3^{\ast} > 0$, exact moment matching, and zero duality gap on `quarticWindow` at $t^{\ast}$.
  6. `hermitian_psd_multiplicity_tail_bound` (Proposition 6.1): quadratic-tangent Schur–Horn $m \ge k$ multiplicity-tail bound on arbitrary `H : Matrix n n ℂ`.
  7. `quarticWindow_multiplicity_tail_certificates` (Theorem 1.3): exact `intervalIntegral` zero-mollifier tail certificates for $k = 2, 3, 4$.
- **Table B (3 classical prerequisites formalized for completeness; excluded from `Statement.lean`, `Headline.lean`, and `comparator.json`):**
  1. `gini_cubic_symmetry_identity` (Lemma 3.1 symmetry step paired with Gini 1912).
  2. `hermitian_psd_trace4_holder_bound` (Remark 5.1 classical Hölder trace inequality).
  3. `multiplicity_tail_closed_form_min` (Remark 6.2 classical Cantelli 1910/1928 one-sided Chebyshev minimizer).

For the complete formal-to-paper boundary audit (including the unformalized analytic number theory inputs), see [`DEPARTURES.md`](DEPARTURES.md).

## Checking the formalization

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker DistinctZeros
lake env leanchecker Solution
lake env leanchecker Headline
uv run --project ../scripts python ../scripts/check_axioms.py
```

Full 5-kernel, 3-language verification (`lake comparator --config comparator.json` with `nanoda_bin`, `con-ron`, `con-leche`, `leanchecker`, `leanchecker-paranoid`, and `lean4lean --fresh Solution`) runs in [`.github/workflows/verify.yml`](../.github/workflows/verify.yml).
