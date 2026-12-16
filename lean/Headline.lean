/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution

/-!
# Inline-Typed Headline Showcase (`Headline.lean`)

Single-file Table-A entry point presenting all seven original theorem statements of
*A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of ζ(s)
via Extended Cubic Schur–Horn Majorization* directly in standard Mathlib types
(with the rational quartic window `ψ(s) = (12 / 1069) * (100 - 149 s² + 120 s⁴)`
inlined directly in the theorem signatures, zero Table-B classical prerequisites,
and `Bucket B = 0`), together with concrete non-vacuity `example` witnesses.
-/

set_option autoImplicit false

namespace DistinctZeros.Headline

open scoped ComplexOrder

/-- **Proposition 2.1 (Extended Cubic Schur–Horn Distinct-Zero Inequality):**
For every finite complex Hermitian positive-semidefinite matrix `H : Matrix n n ℂ` with
positive integer diagonal entries `H i i = (m i : ℂ)` and every `t ∈ [1/18, 1/6]`,
`a₁ (∑ m i) + a₂ Re Tr(H²) - t Re Tr(H³) + c₁ #{i : m i = 1} ≤ |n|`. -/
theorem headline_prop2_1_hermitian_psd_distinct_zeros {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hm : ∀ i : n, 1 ≤ m i) (hdiag : ∀ i : n, H i i = (m i : ℂ))
    {t : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6) :
    (5 / 6 - 6 * t) * (∑ i : n, (m i : ℝ)) +
        (5 * t - 1 / 6) * ((H ^ 2).trace).re - t * ((H ^ 3).trace).re +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i : n, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i : n, (1 : ℝ) :=
  DistinctZeros.hermitian_psd_distinct_zeros_bound H hH m hm hdiag ht1 ht2

/-- **Theorem 1.1 (Exact-Rational Quartic Window Certificate `> 0.85492571`):**
With `ψ(s) = (12 / 1069) * (100 - 149 s² + 120 s⁴)` inlined directly, certifies positivity,
unit normalization, exact `intervalIntegral` moments `M₂(ψ)` and `M₃(ψ)`, and the
distinct-zero bound `> 0.85492571` at `t = 1031 / 18000` and `p₁ = 7127406684 / 10^10`. -/
theorem headline_thm1_1_quartic_distinct_zeros_certificate :
    let ψ : ℝ → ℝ := fun s => (12 / 1069 : ℝ) * (100 - 149 * s ^ 2 + 120 * s ^ 4)
    (∀ s : ℝ, -(1 / 2 : ℝ) ≤ s → s ≤ 1 / 2 → (843 / 1069 : ℝ) ≤ ψ s) ∧
    (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ψ s = 1) ∧
    let t : ℝ := 1031 / 18000
    let a1 : ℝ := 5 / 6 - 6 * t
    let a2 : ℝ := 5 * t - 1 / 6
    let c1 : ℝ := 1 - a1 - a2 ^ 2 / (4 * t)
    let p1 : ℝ := 7127406684 / 10000000000
    let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (ψ s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * ψ u * ψ v)
    let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (ψ s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * ψ u * (ψ v) ^ 2)
    M2 = (584322118 / 439962985 : ℝ) ∧
    M3 = (12050710340847 / 6114165602545 : ℝ) ∧
    (85492571 / 100000000 : ℝ) < a1 + a2 * M2 - t * M3 + c1 * p1 :=
  DistinctZeros.quarticWindow_distinct_zeros_certificate

/-- **Theorem 1.2(i) (Exact `n`-Cycle Parity-Cliff Bandwidth Law):**
Upper bound `cycleL1 xs ≤ 4 * ⌊n/2⌋ * a` for every list in `[-a, a]`, together with
exact sharpness for every `n ≥ 2` and `a ≥ 0`. -/
theorem headline_thm1_2i_cycle_l1_parity_cliff {a : ℝ} (ha : 0 ≤ a) :
    (∀ xs : List ℝ, (∀ x ∈ xs, |x| ≤ a) →
      DistinctZeros.cycleL1 xs ≤ 4 * ((xs.length / 2 : ℕ) : ℝ) * a) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ xs : List ℝ, xs.length = n ∧ (∀ x ∈ xs, |x| ≤ a) ∧
      DistinctZeros.cycleL1 xs = 4 * ((n / 2 : ℕ) : ℝ) * a) :=
  ⟨fun xs hxs => DistinctZeros.cycle_l1_parity_cliff_upper xs hxs,
   fun n hn => DistinctZeros.cycle_l1_parity_cliff_sharp_all ha n hn⟩

/-- **Theorem 1.2(ii) (Zero-Duality-Gap Strassen Optimality & Quartic Primal Positivity):**
Parametric equality for all `t ∈ [1/18, 1/6]` together with strict positivity `ν₂*, ν₃* > 0`,
exact moment matching `(1, M₂(ψ), M₃(ψ))`, and zero duality gap on the quartic window at `t*`. -/
theorem headline_thm1_2ii_strassen_optimality :
    (∀ {t ν₁ ν₂ ν₃ : ℝ}, (1 / 18 : ℝ) ≤ t → t ≤ 1 / 6 →
      let a₁ : ℝ := 5 / 6 - 6 * t
      let a₂ : ℝ := 5 * t - 1 / 6
      let x₀ : ℝ := a₂ / (2 * t)
      let c₁ : ℝ := 1 - a₁ - a₂ ^ 2 / (4 * t)
      let N : ℝ := ν₁ + 2 * ν₂ + 3 * ν₃
      let M₂ : ℝ := (ν₁ / x₀) * x₀ ^ 2 + ν₂ * (2 : ℝ) ^ 2 + ν₃ * (3 : ℝ) ^ 2
      let M₃ : ℝ := (ν₁ / x₀) * x₀ ^ 3 + ν₂ * (2 : ℝ) ^ 3 + ν₃ * (3 : ℝ) ^ 3
      a₁ * N + a₂ * M₂ - t * M₃ + c₁ * ν₁ = ν₁ + ν₂ + ν₃) ∧
    (let ψ : ℝ → ℝ := fun s => (12 / 1069 : ℝ) * (100 - 149 * s ^ 2 + 120 * s ^ 4)
    let p1 : ℝ := 7127406684 / 10000000000
    let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (ψ s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * ψ u * ψ v)
    let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (ψ s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * ψ u * (ψ v) ^ 2)
    let B : ℝ := 6 - 5 * M2 + M3 + p1 / 4
    let tstar : ℝ := (1 / 12 : ℝ) * Real.sqrt (p1 / B)
    let a1 : ℝ := 5 / 6 - 6 * tstar
    let a2 : ℝ := 5 * tstar - 1 / 6
    let x0 : ℝ := a2 / (2 * tstar)
    let c1 : ℝ := 1 - a1 - a2 ^ 2 / (4 * tstar)
    let nu2 : ℝ := (3 * (1 - p1) - (M2 - p1 * x0)) / 2
    let nu3 : ℝ := ((M2 - p1 * x0) - 2 * (1 - p1)) / 3
    (1 / 18 : ℝ) ≤ tstar ∧ tstar ≤ 1 / 6 ∧
    0 < nu2 ∧ 0 < nu3 ∧
    p1 + 2 * nu2 + 3 * nu3 = 1 ∧
    (p1 / x0) * x0 ^ 2 + 4 * nu2 + 9 * nu3 = M2 ∧
    (p1 / x0) * x0 ^ 3 + 8 * nu2 + 27 * nu3 = M3 ∧
    a1 + a2 * M2 - tstar * M3 + c1 * p1 = p1 + nu2 + nu3) :=
  DistinctZeros.quarticWindow_strassen_primal_positive

/-- **Proposition 6.1 (Hermitian PSD `m ≥ k` Multiplicity-Tail Master Inequality):**
For any finite complex Hermitian PSD matrix `H : Matrix n n ℂ` with diagonal entries `m i`,
every `k ≥ 2`, and every `x₀ ∈ [1, k)`,
`(k - x₀)² ∑_{m_i ≥ k} m_i ≤ x₀² (∑ m_i) - 2 x₀ Re Tr(H²) + Re Tr(H³)`. -/
theorem headline_prop6_1_hermitian_psd_multiplicity_tail {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hdiag : ∀ i : n, H i i = (m i : ℂ))
    (x₀ : ℝ) (k : ℕ) (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ < (k : ℝ)) :
    ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ (Finset.univ : Finset n).filter (fun i => k ≤ m i), (m i : ℝ)) ≤
      x₀ ^ 2 * (∑ i : n, (m i : ℝ)) - 2 * x₀ * ((H ^ 2).trace).re + ((H ^ 3).trace).re :=
  DistinctZeros.hermitian_psd_multiplicity_tail_bound H hH m hdiag x₀ k hx₀_lo hx₀_hi

/-- **Theorem 1.3 (Exact-Rational Zero-Mollifier Multiplicity-Tail Certificates):**
With `ψ(s) = (12 / 1069) * (100 - 149 s² + 120 s⁴)` inlined directly, certifies simultaneously
`1 - h₂ > 0.685556`, `h₃ < 0.068967`, `h₃ / 3 < 0.022989`, `h₄ < 0.028187`, and
`h₄ / 4 < 0.007047`. -/
theorem headline_thm1_3_quartic_multiplicity_tails :
    let ψ : ℝ → ℝ := fun s => (12 / 1069 : ℝ) * (100 - 149 * s ^ 2 + 120 * s ^ 4)
    let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (ψ s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * ψ u * ψ v)
    let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (ψ s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * ψ u * (ψ v) ^ 2)
    let x2 : ℝ := 51 / 50
    let h2 : ℝ := (x2 ^ 2 - 2 * x2 * M2 + M3) / (2 - x2) ^ 2
    let x3 : ℝ := 301 / 250
    let h3 : ℝ := (x3 ^ 2 - 2 * x3 * M2 + M3) / (3 - x3) ^ 2
    let x4 : ℝ := 1251 / 1000
    let h4 : ℝ := (x4 ^ 2 - 2 * x4 * M2 + M3) / (4 - x4) ^ 2
    (685556 / 1000000 : ℝ) < 1 - h2 ∧
    h3 < (68967 / 1000000 : ℝ) ∧
    h3 / 3 < (22989 / 1000000 : ℝ) ∧
    h4 < (28187 / 1000000 : ℝ) ∧
    h4 / 4 < (7047 / 1000000 : ℝ) :=
  DistinctZeros.quarticWindow_multiplicity_tail_certificates

/-! ## Non-Vacuity Witnesses (Concrete Mathematical Conclusions) -/

/-- Witness 1: Non-diagonal complex `2 × 2` Hermitian PSD matrix `H = ![![1, I], ![-I, 2]]`
(eigenvalues `(3 ± √5)/2 > 0`) exercising both `headline_prop2_1_hermitian_psd_distinct_zeros`
(`t = 1031 / 18000`) and `headline_prop6_1_hermitian_psd_multiplicity_tail` (`k = 2, x₀ = 51 / 50`). -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := ![![(1 : ℂ), Complex.I], ![-Complex.I, (2 : ℂ)]]
    let m : Fin 2 → ℕ := ![1, 2]
    let t : ℝ := 1031 / 18000
    ((5 / 6 - 6 * t) * (∑ i : Fin 2, (m i : ℝ)) +
        (5 * t - 1 / 6) * ((H ^ 2).trace).re - t * ((H ^ 3).trace).re +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i : Fin 2, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i : Fin 2, (1 : ℝ)) ∧
    (((2 : ℝ) - 51 / 50) ^ 2 *
        (∑ i ∈ (Finset.univ : Finset (Fin 2)).filter (fun i => 2 ≤ m i), (m i : ℝ)) ≤
      (51 / 50 : ℝ) ^ 2 * (∑ i : Fin 2, (m i : ℝ)) -
        2 * (51 / 50) * ((H ^ 2).trace).re + ((H ^ 3).trace).re) := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℂ := ![![(1 : ℂ), Complex.I], ![-Complex.I, (2 : ℂ)]]
  have hH_herm : H.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [H]
  have hH : H.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun x => ?_⟩
    have hform : star x ⬝ᵥ H.mulVec x =
        ((Complex.normSq (x 0 + Complex.I * x 1) + Complex.normSq (x 1) : ℝ) : ℂ) := by
      simp only [H, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, RCLike.star_def, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      apply Complex.ext <;> simp <;> ring
    rw [hform]
    exact_mod_cast add_nonneg (Complex.normSq_nonneg (x 0 + Complex.I * x 1))
      (Complex.normSq_nonneg (x 1))
  exact ⟨headline_prop2_1_hermitian_psd_distinct_zeros H hH ![1, 2]
      (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> simp [H])
      (by norm_num) (by norm_num),
    headline_prop6_1_hermitian_psd_multiplicity_tail H hH ![1, 2]
      (fun i => by fin_cases i <;> simp [H])
      (51 / 50) 2 (by norm_num) (by norm_num)⟩

/-- Witness 2: Concrete sharpness of the parity-cliff bandwidth law at `n = 3` (`a = 1/2`)
and `n = 4` (`a = 1/4`) instantiated directly from `headline_thm1_2i_cycle_l1_parity_cliff`. -/
example :
    (∃ xs : List ℝ, xs.length = 3 ∧ (∀ x ∈ xs, |x| ≤ (1 / 2 : ℝ)) ∧
      DistinctZeros.cycleL1 xs = 4 * ((3 / 2 : ℕ) : ℝ) * (1 / 2)) ∧
    (∃ xs : List ℝ, xs.length = 4 ∧ (∀ x ∈ xs, |x| ≤ (1 / 4 : ℝ)) ∧
      DistinctZeros.cycleL1 xs = 4 * ((4 / 2 : ℕ) : ℝ) * (1 / 4)) :=
  ⟨(headline_thm1_2i_cycle_l1_parity_cliff (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 3 (by decide),
   (headline_thm1_2i_cycle_l1_parity_cliff (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 4 (by decide)⟩

end DistinctZeros.Headline
