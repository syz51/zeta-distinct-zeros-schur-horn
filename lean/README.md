# The Lean Formalization and the Paper

This directory contains a Lean 4 formalization (`leanprover/lean4:v4.33.1`, with Mathlib pinned in `lakefile.toml` and `lake-manifest.json`) of the algebraic, convex-analytic, combinatorial, and exact-rational moment parts of *A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of $\zeta(s)$ via Extended Cubic Schur–Horn Majorization* (`../paper/main.pdf`).

## File layout

- [`DistinctZeros/Defs.lean`](DistinctZeros/Defs.lean) — the five pure mathematical definitions (`cubicMinorant`, `quarticWindow`, `cycleL1Aux`, `cycleL1`, `quadraticTangentMinorant`), with zero proofs.
- [`Statement.lean`](Statement.lean) — a short, human-readable specification listing all 21 formalized theorem statements without proof bodies, paired with [`comparator.json`](comparator.json) (`"challenge_module": "Statement"`, `"solution_module": "Solution"`, `"enable_nanoda": true`). `Statement` is intentionally excluded from `defaultTargets` so that `lake build --wfail` verifies only the zero-`sorry` proof libraries.
- [`DistinctZeros/SpectralZeroBounds.lean`](DistinctZeros/SpectralZeroBounds.lean) — the complete zero-`sorry` proofs of all 21 theorems together with four concrete non-vacuity `example` witnesses.
- [`Solution.lean`](Solution.lean) and [`DistinctZeros.lean`](DistinctZeros.lean) — top-level entry points exporting the proved theorems with zero `sorry`.
- [`DistinctZeros/VerifyAxioms.lean`](DistinctZeros/VerifyAxioms.lean) — `#print axioms` audit target checked by `../scripts/check_axioms.py`.
- [`nanoda_config.json`](nanoda_config.json) — configuration for independent type-checking with the Rust kernel `nanoda_bin`.

## What is formalized and what is not

To keep the formal-to-paper boundary completely transparent:

**Formalized in Lean 4 (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only):**

1. **Extended cubic Schur–Horn distinct-zero chain (Section 2 of the paper):**
   - `cubicMinorant_le_poly` and `cubicMinorant_convex` (Proposition 2.1): pointwise domination $\varphi_t(x) \le -a_2 x^2 + t x^3$ and convexity on $[0, \infty)$ for all $t \in [\frac{1}{18}, \frac{1}{6}]$.
   - `extended_cubic_integer_bound` (Proposition 2.2): discrete bound $a_1 m - \varphi_t(m) + c_1(t)\mathbf{1}_{m=1} \le 1$ for all integers $m \ge 1$, tight at $m = 1, 2, 3$.
   - `schur_horn_cubicMinorant_bound`, `extended_cubic_schur_horn_distinct_zeros`, and `schur_horn_distinct_zeros_from_doubly_stochastic` (Proposition 2.3): the full finite-dimensional doubly-stochastic Jensen / Schur–Horn inequality from a doubly stochastic matrix $P_{ij} \ge 0$ connecting diagonal multiplicities $m_i = \sum_j P_{ij} \lambda_j$ to nonnegative eigenvalues $\lambda_j \ge 0$.
2. **Exact quartic window and `intervalIntegral` moments (Section 4 of the paper):**
   - `quarticWindow_ge_lower` and `quarticWindow_integral_eq_one`: $\psi(s) = \frac{12}{1069}(100 - 149 s^2 + 120 s^4) \ge \frac{843}{1069} > 0$ on $[-\frac{1}{2}, \frac{1}{2}]$ and $\int_{-1/2}^{1/2} \psi(s)\,ds = 1$.
   - `gini_cubic_symmetry_identity` (Lemma 3.1): $4 \int_0^1 F(r)^3\,dr + 6 \int_0^1 F(r)(1 - F(r))\,dr = 2$ for every continuous $F$ satisfying $F(1 - r) = 1 - F(r)$.
   - `quarticWindow_M2_exact` and `quarticWindow_M3_exact` (Proposition 4.1): exact evaluation of $M_2(\psi) = \frac{584322118}{439962985}$ and $M_3(\psi) = \frac{12050710340847}{6114165602545}$ directly via Mathlib `intervalIntegral` and the Fundamental Theorem of Calculus (zero numerical quadrature).
   - `quarticWindow_distinct_zeros_certificate` (Theorem 1.1 numerical core): $0.85492571 < a_1 + a_2 M_2(\psi) - t M_3(\psi) + c_1(t) p_1$ at $t = \frac{1031}{18000}$ and $p_1 = \frac{7127406684}{10^{10}}$.
3. **Sharpness and optimality (Section 5 of the paper):**
   - `cycle_l1_parity_cliff_upper` and `cycle_l1_parity_cliff_sharp` (Theorem 1.2 / Proposition 5.1): exact $n$-cycle $\ell^1$ perimeter law $\sup_{s \in [-a,a]^n} \sum_{j=1}^n \lvert s_j - s_{j+1}\rvert = 4 \lfloor n/2 \rfloor a$, sharp at $n = 3$ and $n = 4$, proving that $n = 3$ is the unique free bandwidth upgrade ($a \le \frac{1}{2}$) inside Rudnick–Sarnak's $\sum \lvert \xi_j \rvert < 2$ zone while $n = 4$ collapses to $a \le \frac{1}{4}$.
   - `strassen_cubic_primal_optimality` (Theorem 1.2 / Proposition 5.2): exact zero-duality-gap primal–dual equality on 3-point multiplicities $(\nu_1, \nu_2, \nu_3)$ and the 4-point eigenvalue spectrum $\{0, x_0, 2, 3\}$.
4. **Zero-mollifier $m \ge k$ multiplicity-tail master theorem (Section 6 of the paper):**
   - `quadraticTangentMinorant_le_poly`, `quadraticTangentMinorant_convex`, `schur_horn_quadraticTangentMinorant_bound`, and `schur_horn_multiplicity_tail_from_doubly_stochastic` (Theorem 1.3 / Proposition 6.1): doubly-stochastic Jensen / Schur–Horn inequality for $\Phi_{x_0}(x) = x(\max(0, x - x_0))^2$ yielding $(k - x_0)^2 \sum_{m_i \ge k} m_i \le x_0^2 N - 2 x_0 M_2 + M_3$ for all $k \ge 2$ and $x_0 \in [1, k)$.
   - `strassen_tail_primal_optimality` (Proposition 6.2): exact zero-duality-gap primal–dual equality on 2-point multiplicities $(\nu_1, \nu_k)$ and 3-point spectrum $\{0, x_0, k\}$.
   - `quarticWindow_multiplicity_tail_certificates` (Theorem 1.3 numerical core): exact `intervalIntegral` certification on `quarticWindow` of pure $n = 3$ simple zeros ($1 - h_2 > 0.685556$), $m \ge 3$ tails ($h_3 < 0.068967$, $h_3 / 3 < 0.022989$), and $m \ge 4$ tails ($h_4 < 0.028187$, $h_4 / 4 < 0.007047$).

**Not formalized in Lean 4 (proved analytically in the paper and/or cited from primary literature):**

- The Riemann Hypothesis itself, the definition of $\zeta(s)$, and the counting functions $N(T), N_s(T), N_d(T), N_{\ge k}(T)$.
- Yuanda Xu's conditional simple-zero lower bound $p_1 = 0.7127406684$ (`arXiv:2611.34546v1`, Theorem 1) and dyadic-to-interval conversion (Lemma 2.1).
- The analytic number theory asymptotics connecting the normalized traces $\frac{1}{N} \mathrm{Tr}(H^n)$ ($n = 2, 3$) of the Bochner positive-semidefinite zero matrix $H$ to the integral functionals $M_2(\psi)$ and $M_3(\psi)$ under RH via Montgomery (1973), Hejhal (1994), Rudnick–Sarnak (1996), and Alpöge–Furman (`arXiv:2608.13637v2`), proved analytically in Section 3 of the paper.
- The spectral theorem for finite Hermitian matrices producing the doubly stochastic matrix $P_{ij} = \lvert U_{ij} \rvert^2$ from unitary diagonalization $H = U \Lambda U^*$ (standard finite-dimensional linear algebra, taken as the input hypothesis `(hP_nn, hP_row, hP_col, hdiag)` to `schur_horn_distinct_zeros_from_doubly_stochastic` and `schur_horn_multiplicity_tail_from_doubly_stochastic`).
- The supplementary numerical comparisons in `../scripts/verify_flint.py` (60-digit FLINT ball arithmetic for the cosine windows, exact $n = 2$ Euler–Lagrange minimum $\mu_2^*$, $a = \frac{1}{4}$ quartic $M_4$ non-binding ratio, and high-degree polynomial variational ceiling `0.8549257193`).

## Checking the formalization

```bash
cd lean
lake build --wfail
lake build Statement
lake env leanchecker DistinctZeros.Defs DistinctZeros.SpectralZeroBounds Solution
uv run --project ../scripts python ../scripts/check_axioms.py
```

For independent verification against the Rust kernel `nanoda_bin` (as configured in `comparator.json` and `nanoda_config.json`), see [`../.github/workflows/verify.yml`](../.github/workflows/verify.yml).
