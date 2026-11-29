# The Lean Formalization and the Paper

This directory contains a Lean 4 formalization (`leanprover/lean4:v4.33.1`, with Mathlib pinned in `lakefile.toml` and `lake-manifest.json`) of the algebraic, convex-analytic, combinatorial, and exact-rational moment parts of *A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of* $\zeta(s)$ *via Extended Cubic Schur–Horn Majorization* (`../paper/zeta-distinct-zeros-schur-horn.pdf`).

## File layout

- [`DistinctZeros/Defs.lean`](DistinctZeros/Defs.lean) — the five pure mathematical definitions (`cubicMinorant`, `quarticWindow`, `cycleL1Aux`, `cycleL1`, `quadraticTangentMinorant`), with zero proofs.
- [`Statement.lean`](Statement.lean) — a short, human-readable specification listing all 27 formalized theorem statements without proof bodies, paired with [`comparator.json`](comparator.json) (`"challenge_module": "Statement"`, `"solution_module": "Solution"`, `"enable_nanoda": true`). `Statement` is intentionally excluded from `defaultTargets` so that `lake build --wfail` verifies only the zero-`sorry` proof libraries.
- [`DistinctZeros/SpectralZeroBounds.lean`](DistinctZeros/SpectralZeroBounds.lean) — zero-`sorry` proofs of the 21 convexity, doubly-stochastic Schur–Horn, exact quartic `intervalIntegral`, parity-cliff, Strassen, and multiplicity-tail theorems, plus 4 non-vacuity `example` witnesses.
- [`DistinctZeros/HermitianSpectral.lean`](DistinctZeros/HermitianSpectral.lean) — zero-`sorry` proofs of the 6 matrix-level and sharpness theorems (`hermitian_psd_distinct_zeros_bound`, `hermitian_psd_multiplicity_tail_bound`, `hermitian_psd_trace4_holder_bound`, `cycle_l1_parity_cliff_sharp_all`, `multiplicity_tail_closed_form_min`, `quarticWindow_strassen_primal_positive`) plus 1 concrete `2 × 2` complex Hermitian PSD matrix witness.
- [`Solution.lean`](Solution.lean) and [`DistinctZeros.lean`](DistinctZeros.lean) — top-level entry points exporting all 27 proved theorems with zero `sorry`.
- [`DistinctZeros/VerifyAxioms.lean`](DistinctZeros/VerifyAxioms.lean) — `#print axioms` audit target checked by `../scripts/check_axioms.py`.
- [`nanoda_config.json`](nanoda_config.json) — configuration for standalone independent type-checking with the Rust kernel `nanoda_bin`.

## What is formalized and what is not

To keep the formal-to-paper boundary completely transparent:

**Formalized in Lean 4 (27 theorems, zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):**

1. **Extended cubic Schur–Horn distinct-zero chain (Section 2 of the paper):**
   - `cubicMinorant_le_poly` and `cubicMinorant_convex` (Proposition 2.1): pointwise domination $\varphi_t(x) \le -a_2 x^2 + t x^3$ and convexity on $[0, \infty)$ for all $t \in [\frac{1}{18}, \frac{1}{6}]$.
   - `extended_cubic_integer_bound` (Proposition 2.2): discrete bound $a_1 m - \varphi_t(m) + c_1(t)\mathbf{1}_{m=1} \le 1$ for all integers $m \ge 1$, tight at $m = 1, 2, 3$.
   - `schur_horn_cubicMinorant_bound`, `extended_cubic_schur_horn_distinct_zeros`, `schur_horn_distinct_zeros_from_doubly_stochastic`, and `hermitian_psd_distinct_zeros_bound` (Proposition 2.3): the full finite-dimensional spectral theorem + doubly-stochastic Jensen / Schur–Horn inequality proved directly on arbitrary complex Hermitian positive-semidefinite matrices `H : Matrix n n ℂ` (`H.PosSemidef`).
2. **Exact quartic window and `intervalIntegral` moments (Section 4 of the paper):**
   - `quarticWindow_ge_lower` and `quarticWindow_integral_eq_one`: $\psi(s) = \frac{12}{1069}(100 - 149 s^2 + 120 s^4) \ge \frac{843}{1069} > 0$ on $[-\frac{1}{2}, \frac{1}{2}]$ and $\int_{-1/2}^{1/2} \psi(s)\,ds = 1$.
   - `gini_cubic_symmetry_identity` (Lemma 3.1): $4 \int_0^1 F(r)^3\,dr + 6 \int_0^1 F(r)(1 - F(r))\,dr = 2$ for every continuous $F$ satisfying $F(1 - r) = 1 - F(r)$.
   - `quarticWindow_M2_exact` and `quarticWindow_M3_exact` (Proposition 4.1): exact evaluation of $M_2(\psi) = \frac{584322118}{439962985}$ and $M_3(\psi) = \frac{12050710340847}{6114165602545}$ directly via Mathlib `intervalIntegral` and the Fundamental Theorem of Calculus (zero numerical quadrature).
   - `quarticWindow_distinct_zeros_certificate` (Theorem 1.1 numerical core): $0.85492571 < a_1 + a_2 M_2(\psi) - t M_3(\psi) + c_1(t) p_1$ at $t = \frac{1031}{18000}$ and $p_1 = \frac{7127406684}{10^{10}}$.
3. **Sharpness and optimality (Section 5 of the paper):**
   - `cycle_l1_parity_cliff_upper`, `cycle_l1_parity_cliff_sharp`, and `cycle_l1_parity_cliff_sharp_all` (Theorem 1.2 / Proposition 5.1): exact $`n`$-cycle $\ell^1$ perimeter law $\sup_{s \in [-a,a]^n} \sum_{j=1}^n \lvert s_j - s_{j+1}\rvert = 4 \lfloor n/2 \rfloor a$, sharp for every $n \ge 2$, proving that $n = 3$ is the unique free bandwidth upgrade ($a \le \frac{1}{2}$) inside Rudnick–Sarnak's $\sum \lvert \xi_j \rvert < 2$ zone while $n = 4$ collapses to $a \le \frac{1}{4}$.
   - `hermitian_psd_trace4_holder_bound` (Theorem 1.2(i)): finite-matrix Hölder bound $(\mathrm{Re}\,\mathrm{Tr}(H^2))^3 \le (\mathrm{Re}\,\mathrm{Tr}(H))^2 \cdot \mathrm{Re}\,\mathrm{Tr}(H^4)$ directly on arbitrary complex Hermitian PSD matrices `H : Matrix n n ℂ`.
   - `strassen_cubic_primal_optimality` and `quarticWindow_strassen_primal_positive` (Theorem 1.2 / Proposition 5.2): exact zero-duality-gap primal–dual equality on 3-point multiplicities $(\nu_1, \nu_2, \nu_3)$ and the 4-point eigenvalue spectrum $\{0, x_0, 2, 3\}$, together with strict positivity $\nu_2^{\ast}, \nu_3^{\ast} > 0$, $t^{\ast} \in [\frac{1}{18}, \frac{1}{6}]$, and exact moment matching on `quarticWindow`.
4. **Zero-mollifier $m \ge k$ multiplicity-tail master theorem (Section 6 of the paper):**
   - `quadraticTangentMinorant_le_poly`, `quadraticTangentMinorant_convex`, `schur_horn_quadraticTangentMinorant_bound`, `schur_horn_multiplicity_tail_from_doubly_stochastic`, and `hermitian_psd_multiplicity_tail_bound` (Theorem 1.3 / Proposition 6.1): Hermitian spectral theorem + doubly-stochastic Schur–Horn inequality for $\Phi_{x_0}(x) = x(\max(0, x - x_0))^2$ proved directly on `H : Matrix n n ℂ`.
   - `strassen_tail_primal_optimality` and `multiplicity_tail_closed_form_min` (Proposition 6.2): exact zero-duality-gap primal–dual equality on 2-point multiplicities $(\nu_1, \nu_k)$ and 3-point spectrum $\{0, x_0, k\}$, plus exact closed-form minimizer $x_0^{\ast} = \frac{k M_2 - M_3}{k - M_2} \in [1, k)$.
   - `quarticWindow_multiplicity_tail_certificates` (Theorem 1.3 numerical core): exact `intervalIntegral` certification on `quarticWindow` of pure $n = 3$ simple zeros ($1 - h_2 > 0.685556$), $m \ge 3$ tails ($h_3 < 0.068967$, $h_3 / 3 < 0.022989$), and $m \ge 4$ tails ($h_4 < 0.028187$, $h_4 / 4 < 0.007047$).

**Not formalized in Lean 4 (proved analytically in the paper and/or cited from primary literature):**

- The Riemann Hypothesis itself, the definition of $\zeta(s)$, and the counting functions $N(T), N_s(T), N_d(T), N_{\ge k}(T)$.
- Yuanda Xu's conditional simple-zero lower bound $p_1 = 0.7127406684$ (`arXiv:2611.34546v1`, Theorem 1) and dyadic-to-interval conversion (Lemma 2.1) — a 26-page mollified mixed-moment preprint not itself formalized in Lean.
- The analytic number theory asymptotics connecting the normalized traces $\frac{1}{N} \mathrm{Tr}(H^n)$ ($n = 2, 3$) of the Bochner positive-semidefinite zero matrix $H$ to the integral functionals $M_2(\psi)$ and $M_3(\psi)$ under RH via Montgomery (1973), Hejhal (1994), and Rudnick–Sarnak (1996), proved analytically in Section 3 of the paper (formalizing Hejhal's triple correlation and Rudnick–Sarnak's $`n`$-level correlation from Mathlib's `riemannZeta` would require a separate multi-month analytic number theory library).
- Background comparison figures in `../scripts/verify_flint.py` (not used to prove Theorems 1.1–1.3): 60-digit FLINT ball arithmetic for the cosine comparison windows in Table 1, the classical $n = 2$ bandlimited baseline $\mu_2^{\ast} = \frac{1}{2} + \frac{1}{\sqrt{2}}\cot(\frac{1}{\sqrt{2}})$ of Carneiro–Chandee–Littmann–Milinovich (2017, Cor. 14), and the empirical degree-12 polynomial variational ceiling `0.8549257193` in Remark 4.2.

## Checking the formalization

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker DistinctZeros.Defs DistinctZeros.SpectralZeroBounds DistinctZeros.HermitianSpectral Solution
uv run --project ../scripts python ../scripts/check_axioms.py
```

For independent verification against the Rust kernel `nanoda_bin` (as configured in `comparator.json` and `nanoda_config.json`), see [`../.github/workflows/verify.yml`](../.github/workflows/verify.yml).
