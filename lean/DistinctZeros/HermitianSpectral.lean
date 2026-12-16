/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Complex.Basic
import DistinctZeros.SpectralZeroBounds

/-!
# Complex Hermitian PSD Spectral Theorem, General-`n` Parity Cliff & Strassen Optimality

Closes the finite-dimensional Hermitian spectral theorem directly inside Lean 4 (using Mathlib's
`Matrix.IsHermitian.spectral_theorem` and `Matrix.PosSemidef.eigenvalues_nonneg`).

Table-A public theorems proved in this file (exported in `Statement.lean` / `comparator.json`):
1. `hermitian_psd_distinct_zeros_bound` (Proposition 2.1 on arbitrary `H : Matrix n n ℂ`);
2. `hermitian_psd_multiplicity_tail_bound` (Proposition 6.1 on arbitrary `H : Matrix n n ℂ`);
3. `cycle_l1_parity_cliff_sharp_all` (Theorem 1.2(i) sharpness for every `n ≥ 2`);
4. `quarticWindow_strassen_primal_positive` (Theorem 1.2(ii) general-`t` Strassen equality and
   strictly positive quartic-window primal witness at `t*`).

Table-B known / classical prerequisites formalized for completeness (excluded from `comparator.json`):
- `hermitian_psd_trace4_holder_bound` (textbook Hölder trace bound for Remark 5.1);
- `multiplicity_tail_closed_form_min` (classical Cantelli 1910/1928 closed-form minimizer for Remark 6.2).
-/

namespace DistinctZeros

open Matrix
open scoped ComplexOrder

/-! ## Part 1: Complex Hermitian PSD Spectral Helpers (`H = U Λ U*`) -/

private lemma hermitian_pow_trace_re {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : ℕ) :
    ((H ^ k).trace).re = ∑ j : n, (hH.eigenvalues j) ^ k := by
  let U := hH.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (fun j => (hH.eigenvalues j : ℂ))
  have hU_mul_star : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
    simpa [← Unitary.coe_star] using Unitary.coe_mul_star_self U
  have hU_star_mul : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
    simpa [← Unitary.coe_star] using Unitary.coe_star_mul_self U
  have hspec : H = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def, ← Unitary.coe_star] using
      hH.spectral_theorem
  have hpow : H ^ k = (U : Matrix n n ℂ) * D ^ k * star (U : Matrix n n ℂ) := by
    induction k with
    | zero =>
      simp [hU_mul_star]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      calc
        ((U : Matrix n n ℂ) * D ^ k * star (U : Matrix n n ℂ)) *
            ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ))
            = (U : Matrix n n ℂ) * D ^ k *
                ((star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * D) * star (U : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
        _ = (U : Matrix n n ℂ) * (D ^ k * D) * star (U : Matrix n n ℂ) := by
          rw [hU_star_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have htr : (H ^ k).trace = (D ^ k).trace := by
    rw [hpow, Matrix.trace_mul_comm ((U : Matrix n n ℂ) * D ^ k) (star (U : Matrix n n ℂ)),
      ← Matrix.mul_assoc, hU_star_mul, Matrix.one_mul]
  rw [htr, diagonal_pow, trace_diagonal]
  simp only [Complex.re_sum, Pi.pow_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcast : ((hH.eigenvalues j : ℂ) ^ k) = (((hH.eigenvalues j) ^ k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

private lemma hermitian_diag_doubly_stochastic {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    let U : Matrix n n ℂ := hH.eigenvectorUnitary
    let P : n → n → ℝ := fun i j => Complex.normSq (U i j)
    (∀ i j, 0 ≤ P i j) ∧
    (∀ i, ∑ j : n, P i j = 1) ∧
    (∀ j, ∑ i : n, P i j = 1) ∧
    (∀ i, (H i i).re = ∑ j : n, P i j * hH.eigenvalues j) := by
  intro U P
  have hU_mul_star : U * star U = 1 := by
    simpa [U, ← Unitary.coe_star] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := by
    simpa [U, ← Unitary.coe_star] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h_mul_conj : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    simpa [RCLike.star_def] using Complex.mul_conj z
  have h_conj_mul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
    rw [mul_comm]; exact h_mul_conj z
  refine ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_, ?_⟩
  · intro i
    have h1 := congr_fun (congr_fun hU_mul_star i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
    have h2 : (∑ j : n, U i j * star (U i j)).re = (1 : ℂ).re := congr_arg Complex.re h1
    simp only [Complex.re_sum, h_mul_conj, Complex.ofReal_re, Complex.one_re] at h2
    exact h2
  · intro j
    have h1 := congr_fun (congr_fun hU_star_mul j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
    have h2 : (∑ i : n, star (U i j) * U i j).re = (1 : ℂ).re := congr_arg Complex.re h1
    simp only [Complex.re_sum, h_conj_mul, Complex.ofReal_re, Complex.one_re] at h2
    exact h2
  · intro i
    let D : Matrix n n ℂ := diagonal (fun j => (hH.eigenvalues j : ℂ))
    have hspec : H = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def, ← Unitary.coe_star] using
        hH.spectral_theorem
    have hentry : H i i = ∑ j : n, (U i j * star (U i j)) * (hH.eigenvalues j : ℂ) := by
      calc
        H i i = (U * D * star U) i i := congr_fun (congr_fun hspec i) i
        _ = ∑ j : n, (U * D) i j * (star U) j i := by rw [Matrix.mul_apply]
        _ = ∑ j : n, (U i j * star (U i j)) * (hH.eigenvalues j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_apply]
          simp only [D, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Matrix.star_apply]
          ring
    rw [hentry, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h_mul_conj]
    have hcast :
        (Complex.normSq (U i j) : ℂ) * (hH.eigenvalues j : ℂ) =
          ((Complex.normSq (U i j) * hH.eigenvalues j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]

/-! ## Part 2: Propositions 2.1 & 6.1 and Remark 5.1 Hölder Bound Directly on `Matrix n n ℂ` -/

/-- **Table A (Proposition 2.1 Directly on Complex Hermitian PSD Matrices):**
For any finite Hermitian positive-semidefinite matrix `H : Matrix n n ℂ` with positive integer
diagonal entries `H i i = (m i : ℂ)` (`1 ≤ m i`) and any `t ∈ [1/18, 1/6]`,
`a₁ (∑ m i) + a₂ Re Tr(H²) - t Re Tr(H³) + c₁ #{i : m i = 1} ≤ |n|`.
Applies Schur (1923) / Horn (1954) unitary doubly-stochastic majorization and Karamata (1932)
convexity to the one-parameter cubic minorant `φ_t`. -/
theorem hermitian_psd_distinct_zeros_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hm : ∀ i : n, 1 ≤ m i) (hdiag : ∀ i : n, H i i = (m i : ℂ))
    {t : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6) :
    (5 / 6 - 6 * t) * (∑ i : n, (m i : ℝ)) +
        (5 * t - 1 / 6) * ((H ^ 2).trace).re - t * ((H ^ 3).trace).re +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i : n, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i : n, (1 : ℝ) := by
  have hds := hermitian_diag_doubly_stochastic hH.isHermitian
  have htr2 := hermitian_pow_trace_re hH.isHermitian 2
  have htr3 := hermitian_pow_trace_re hH.isHermitian 3
  rw [htr2, htr3]
  refine schur_horn_distinct_zeros_from_doubly_stochastic
    (s := Finset.univ) (u := Finset.univ)
    (fun i j => Complex.normSq ((hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i j))
    m hH.isHermitian.eigenvalues
    (fun i _ => hm i) ht1 ht2
    (fun i _ j _ => hds.1 i j)
    (fun i _ => hds.2.1 i)
    (fun j _ => hds.2.2.1 j)
    (fun j _ => hH.eigenvalues_nonneg j)
    (fun i _ => ?_)
  have hre : (H i i).re = (m i : ℝ) := by rw [hdiag i]; simp
  rw [← hre]
  exact hds.2.2.2 i

/-- **Table A (Proposition 6.1 Directly on Complex Hermitian PSD Matrices):**
For any finite Hermitian positive-semidefinite matrix `H : Matrix n n ℂ` with diagonal entries
`H i i = (m i : ℂ)`, every `k ≥ 2`, and every `x₀ ∈ [1, k)`,
`(k - x₀)² ∑_{m_i ≥ k} m_i ≤ x₀² (∑ m_i) - 2 x₀ Re Tr(H²) + Re Tr(H³)`. -/
theorem hermitian_psd_multiplicity_tail_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hdiag : ∀ i : n, H i i = (m i : ℂ))
    (x₀ : ℝ) (k : ℕ) (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ < (k : ℝ)) :
    ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ (Finset.univ : Finset n).filter (fun i => k ≤ m i), (m i : ℝ)) ≤
      x₀ ^ 2 * (∑ i : n, (m i : ℝ)) - 2 * x₀ * ((H ^ 2).trace).re + ((H ^ 3).trace).re := by
  have hds := hermitian_diag_doubly_stochastic hH.isHermitian
  have htr2 := hermitian_pow_trace_re hH.isHermitian 2
  have htr3 := hermitian_pow_trace_re hH.isHermitian 3
  rw [htr2, htr3]
  refine schur_horn_multiplicity_tail_from_doubly_stochastic
    (s := Finset.univ) (u := Finset.univ)
    (fun i j => Complex.normSq ((hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i j))
    m hH.isHermitian.eigenvalues x₀ k hx₀_lo hx₀_hi
    (fun i _ j _ => hds.1 i j)
    (fun i _ => hds.2.1 i)
    (fun j _ => hds.2.2.1 j)
    (fun j _ => hH.eigenvalues_nonneg j)
    (fun i _ => ?_)
  have hre : (H i i).re = (m i : ℝ) := by rw [hdiag i]; simp
  rw [← hre]
  exact hds.2.2.2 i

/-- **Table B (Known / Classical Prerequisite — Textbook Hölder Trace Inequality for Remark 5.1):**
Proved directly on any finite Hermitian positive-semidefinite matrix `H : Matrix n n ℂ`.
Formalized for completeness; excluded from Table A, `Headline.lean`, and `comparator.json`. -/
theorem hermitian_psd_trace4_holder_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) :
    (((H ^ 2).trace).re) ^ 3 ≤ ((H.trace).re) ^ 2 * ((H ^ 4).trace).re := by
  have h1 : (H.trace).re = ∑ j : n, hH.isHermitian.eigenvalues j := by
    simpa [pow_one] using hermitian_pow_trace_re hH.isHermitian 1
  have h2 := hermitian_pow_trace_re hH.isHermitian 2
  have h4 := hermitian_pow_trace_re hH.isHermitian 4
  rw [h1, h2, h4]
  set lam := hH.isHermitian.eigenvalues
  have hnn : ∀ j : n, 0 ≤ lam j := hH.eigenvalues_nonneg
  set S1 : ℝ := ∑ j : n, lam j
  set S2 : ℝ := ∑ j : n, lam j ^ 2
  set S3 : ℝ := ∑ j : n, lam j ^ 3
  set S4 : ℝ := ∑ j : n, lam j ^ 4
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun j _ => hnn j
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun j _ => pow_nonneg (hnn j) 3
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun j _ => pow_nonneg (hnn j) 4
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun j => Real.sqrt (lam j)) (fun j => Real.sqrt (lam j) * lam j)
    have hL : ∑ j : n, Real.sqrt (lam j) * (Real.sqrt (lam j) * lam j) = S2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnn j)]; ring
    have hR1 : ∑ j : n, (Real.sqrt (lam j)) ^ 2 = S1 := by
      refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn j)
    have hR2 : ∑ j : n, (Real.sqrt (lam j) * lam j) ^ 2 = S3 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hnn j)]; ring
    rw [hL, hR1, hR2] at h
    exact h
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun j => lam j) (fun j => lam j ^ 2)
    have hL : ∑ j : n, lam j * lam j ^ 2 = S3 := by
      refine Finset.sum_congr rfl fun j _ => by ring
    have hR2 : ∑ j : n, (lam j ^ 2) ^ 2 = S4 := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hR2] at h
    exact h
  by_cases hS2_zero : S2 = 0
  · rw [hS2_zero]; simp only [zero_pow (by norm_num : 3 ≠ 0)]; exact mul_nonneg (sq_nonneg S1) hS4_nn
  · have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2_zero)
    have h4step : S2 ^ 4 ≤ S1 ^ 2 * S2 * S4 := by
      calc
        S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
        _ ≤ (S1 * S3) ^ 2 := by nlinarith
        _ = S1 ^ 2 * S3 ^ 2 := by ring
        _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S1)
        _ = S1 ^ 2 * S2 * S4 := by ring
    nlinarith

/-! ## Part 3: General-`n` Parity-Cliff Sharpness & Closed-Form Multiplicity-Tail Minimum -/

private def altPairList (a : ℝ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => -a :: a :: altPairList a k

private lemma altPairList_length (a : ℝ) (k : ℕ) : (altPairList a k).length = 2 * k := by
  induction k with
  | zero => simp [altPairList]
  | succ k ih => simp [altPairList, ih]; omega

private lemma altPairList_mem_abs (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    ∀ x ∈ altPairList a k, |x| ≤ a := by
  induction k with
  | zero => simp [altPairList]
  | succ k ih =>
    intro x hx
    simp only [altPairList, List.mem_cons] at hx
    rcases hx with rfl | rfl | hrest
    · rw [abs_neg, abs_of_nonneg ha]
    · rw [abs_of_nonneg ha]
    · exact ih x hrest

private lemma cycleL1Aux_altPairList (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : 1 ≤ k) :
    cycleL1Aux (-a) (altPairList a k) = 4 * (k : ℝ) * a := by
  have h2a : |-a - a| = 2 * a := by
    rw [show -a - a = -(2 * a) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have h2a' : |a - -a| = 2 * a := by
    rw [show a - -a = 2 * a by ring, abs_of_nonneg (by linarith)]
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [altPairList, cycleL1Aux]
      rw [h2a, h2a']; ring
    | succ m =>
      have hih := ih (by omega)
      change |-a - a| + (|a - -a| + cycleL1Aux (-a) (altPairList a (m + 1))) = _
      rw [h2a, h2a', hih]
      push_cast; ring

private lemma cycleL1Aux_altPairList_odd (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : 1 ≤ k) :
    cycleL1Aux (-a) (altPairList a k ++ [-a]) = 4 * (k : ℝ) * a := by
  have h2a : |-a - a| = 2 * a := by
    rw [show -a - a = -(2 * a) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have h2a' : |a - -a| = 2 * a := by
    rw [show a - -a = 2 * a by ring, abs_of_nonneg (by linarith)]
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [altPairList, List.cons_append, List.nil_append, cycleL1Aux, sub_self, abs_zero]
      rw [h2a, h2a']; ring
    | succ m =>
      have hih := ih (by omega)
      change |-a - a| + (|a - -a| + cycleL1Aux (-a) (altPairList a (m + 1) ++ [-a])) = _
      rw [h2a, h2a', hih]
      push_cast; ring

/-- **Table A (Theorem 1.2(i) General-`n` Sharpness of the Parity-Cliff Bandwidth Law):**
For every integer `n ≥ 2` and real `a ≥ 0`, there exists a tuple `xs : List ℝ` of length `n` with
entries in `[-a, a]` achieving `cycleL1 xs = 4 * ⌊n/2⌋ * a`. -/
theorem cycle_l1_parity_cliff_sharp_all {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (hn : 2 ≤ n) :
    ∃ xs : List ℝ, xs.length = n ∧ (∀ x ∈ xs, |x| ≤ a) ∧
      cycleL1 xs = 4 * ((n / 2 : ℕ) : ℝ) * a := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hdiv : n / 2 = k := by omega
    refine ⟨altPairList a k, ?_, altPairList_mem_abs a ha k, ?_⟩
    · rw [altPairList_length]; omega
    · rw [hdiv]
      cases k with
      | zero => omega
      | succ m =>
        simpa [altPairList, cycleL1] using cycleL1Aux_altPairList a ha (m + 1) (by omega)
  · have hk1 : 1 ≤ k := by omega
    have hdiv : n / 2 = k := by omega
    refine ⟨altPairList a k ++ [-a], ?_, ?_, ?_⟩
    · simp [altPairList_length]; omega
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h1 | rfl
      · exact altPairList_mem_abs a ha k x h1
      · rw [abs_neg, abs_of_nonneg ha]
    · rw [hdiv]
      cases k with
      | zero => omega
      | succ m =>
        simpa [altPairList, List.cons_append, cycleL1] using
          cycleL1Aux_altPairList_odd a ha (m + 1) (by omega)

/-- **Table B (Known / Classical Prerequisite — Cantelli 1910/1928 Closed-Form Tail Minimizer):**
Under `1 < M₂ < k` and `M₂² ≤ M₃ ≤ (k + 1) M₂ - k`, minimizing the size-biased quadratic bound
`(x₀² - 2 x₀ M₂ + M₃) / (k - x₀)²` over `x₀ ∈ [1, k)` reproduces Cantelli's one-sided Chebyshev
inequality (1910, 1928) at `x₀* = (k M₂ - M₃) / (k - M₂)` with value
`(M₃ - M₂²) / (k² - 2 k M₂ + M₃)`. Formalized for completeness; excluded from Table A,
`Headline.lean`, and `comparator.json`. -/
theorem multiplicity_tail_closed_form_min {M2 M3 : ℝ} {k : ℕ}
    (_hM2_lo : 1 < M2) (hM2_hi : M2 < (k : ℝ))
    (hM3_lo : M2 ^ 2 ≤ M3) (hM3_hi : M3 ≤ ((k : ℝ) + 1) * M2 - (k : ℝ)) :
    let xstar : ℝ := ((k : ℝ) * M2 - M3) / ((k : ℝ) - M2)
    1 ≤ xstar ∧ xstar < (k : ℝ) ∧
    (xstar ^ 2 - 2 * xstar * M2 + M3) / ((k : ℝ) - xstar) ^ 2 =
      (M3 - M2 ^ 2) / ((k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3) ∧
    ∀ x₀ : ℝ, 1 ≤ x₀ → x₀ < (k : ℝ) →
      (M3 - M2 ^ 2) / ((k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3) ≤
        (x₀ ^ 2 - 2 * x₀ * M2 + M3) / ((k : ℝ) - x₀) ^ 2 := by
  have hkM2 : 0 < (k : ℝ) - M2 := by linarith
  have hden : 0 < (k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3 := by nlinarith
  dsimp only
  have hx_lo : 1 ≤ ((k : ℝ) * M2 - M3) / ((k : ℝ) - M2) := by
    rw [le_div_iff₀ hkM2]; linarith
  have hx_hi : ((k : ℝ) * M2 - M3) / ((k : ℝ) - M2) < (k : ℝ) := by
    rw [div_lt_iff₀ hkM2]; linarith
  refine ⟨hx_lo, hx_hi, ?_, ?_⟩
  · have hkx_ne : (k : ℝ) - ((k : ℝ) * M2 - M3) / ((k : ℝ) - M2) ≠ 0 := by linarith
    have hkM2_ne : (k : ℝ) - M2 ≠ 0 := ne_of_gt hkM2
    have hden_ne : (k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3 ≠ 0 := ne_of_gt hden
    rw [div_eq_div_iff (pow_ne_zero 2 hkx_ne) hden_ne]
    field_simp [hkM2_ne]
    ring
  · intro x₀ _ hx₀_hi
    have hkx : 0 < (k : ℝ) - x₀ := by linarith
    rw [div_le_div_iff₀ hden (sq_pos_of_pos hkx)]
    have hdiff :
        (x₀ ^ 2 - 2 * x₀ * M2 + M3) * ((k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3) -
          (M3 - M2 ^ 2) * ((k : ℝ) - x₀) ^ 2 =
        (((k : ℝ) - M2) * x₀ - ((k : ℝ) * M2 - M3)) ^ 2 := by
      ring
    have hsq : 0 ≤ (((k : ℝ) - M2) * x₀ - ((k : ℝ) * M2 - M3)) ^ 2 := sq_nonneg _
    linarith

private lemma strassen_primal_gap_identity {p1 M2 M3 tstar : ℝ}
    (ht1 : (1 / 18 : ℝ) ≤ tstar)
    (hM3 : let x0 := (5 * tstar - 1 / 6) / (2 * tstar)
           let nu2 := (3 * (1 - p1) - (M2 - p1 * x0)) / 2
           let nu3 := ((M2 - p1 * x0) - 2 * (1 - p1)) / 3
           (p1 / x0) * x0 ^ 3 + 8 * nu2 + 27 * nu3 = M3) :
    let x0 := (5 * tstar - 1 / 6) / (2 * tstar)
    let nu2 := (3 * (1 - p1) - (M2 - p1 * x0)) / 2
    let nu3 := ((M2 - p1 * x0) - 2 * (1 - p1)) / 3
    (5 / 6 - 6 * tstar) + (5 * tstar - 1 / 6) * M2 - tstar * M3 +
      (1 - (5 / 6 - 6 * tstar) - (5 * tstar - 1 / 6) ^ 2 / (4 * tstar)) * p1 =
    p1 + nu2 + nu3 := by
  dsimp only at hM3 ⊢
  have hts_ne : tstar ≠ 0 := by linarith
  have hx0_ne : (5 * tstar - 1 / 6) / (2 * tstar) ≠ 0 :=
    ne_of_gt (div_pos (by linarith) (by linarith))
  rw [← hM3]
  field_simp [hts_ne, hx0_ne]
  ring

/-- **Table A (Theorem 1.2(ii) Zero-Duality-Gap Strassen Optimality & Quartic Primal Witness):**
Proves inside Lean 4:
1. For every `t ∈ [1/18, 1/6]` and arbitrary real weights `(ν₁, ν₂, ν₃)`, the induced moments
   `(N, M₂, M₃)` of the 4-point spectrum `{0, x₀(t), 2, 3}` attain exact equality in the extended
   cubic Schur–Horn bound;
2. For the exact kernel-certified `intervalIntegral` moments `M₂(ψ)` and `M₃(ψ)` of `quarticWindow`
   and Xu's `p₁ = 7127406684 / 10^10`, at the stationary parameter `t* = (1/12) √(p₁ / B)`
   (`B = 6 - 5 M₂ + M₃ + p₁/4`), we have `t* ∈ [1/18, 1/6]`, strictly positive multiplicity weights
   `ν₂* > 0` and `ν₃* > 0`, exact moment matching `(1, M₂, M₃)`, and exact zero duality gap. -/
theorem quarticWindow_strassen_primal_positive :
    (∀ {t ν₁ ν₂ ν₃ : ℝ}, (1 / 18 : ℝ) ≤ t → t ≤ 1 / 6 →
      let a₁ : ℝ := 5 / 6 - 6 * t
      let a₂ : ℝ := 5 * t - 1 / 6
      let x₀ : ℝ := a₂ / (2 * t)
      let c₁ : ℝ := 1 - a₁ - a₂ ^ 2 / (4 * t)
      let N : ℝ := ν₁ + 2 * ν₂ + 3 * ν₃
      let M₂ : ℝ := (ν₁ / x₀) * x₀ ^ 2 + ν₂ * (2 : ℝ) ^ 2 + ν₃ * (3 : ℝ) ^ 2
      let M₃ : ℝ := (ν₁ / x₀) * x₀ ^ 3 + ν₂ * (2 : ℝ) ^ 3 + ν₃ * (3 : ℝ) ^ 3
      a₁ * N + a₂ * M₂ - t * M₃ + c₁ * ν₁ = ν₁ + ν₂ + ν₃) ∧
    (let p1 : ℝ := 7127406684 / 10000000000
    let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * quarticWindow v)
    let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * (quarticWindow v) ^ 2)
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
    a1 + a2 * M2 - tstar * M3 + c1 * p1 = p1 + nu2 + nu3) := by
  refine ⟨?_, ?_⟩
  · intro t ν₁ ν₂ ν₃ ht1 _
    have ht : t ≠ 0 := by linarith
    have ha2 : 5 * t - 1 / 6 ≠ 0 := by linarith
    dsimp only
    field_simp [ht, ha2]
    ring
  dsimp only
  rw [quarticWindow_M2_exact, quarticWindow_M3_exact]
  set p1 : ℝ := 7127406684 / 10000000000
  set M2 : ℝ := 584322118 / 439962985
  set M3 : ℝ := 12050710340847 / 6114165602545
  set B : ℝ := 6 - 5 * M2 + M3 + p1 / 4
  set tstar : ℝ := (1 / 12 : ℝ) * Real.sqrt (p1 / B)
  have hB_pos : 0 < B := by dsimp [B, M2, M3, p1]; norm_num
  have hp1_pos : 0 < p1 := by dsimp [p1]; norm_num
  have hts_nn : 0 ≤ tstar := by dsimp [tstar]; positivity
  have hts_sq : tstar ^ 2 = p1 / (144 * B) := by
    dsimp [tstar]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hp1_pos) (le_of_lt hB_pos))]
    ring
  have hts_lo_sq : (5727 / 100000 : ℝ) ^ 2 < p1 / (144 * B) := by
    dsimp [B, M2, M3, p1]; norm_num
  have hts_hi_sq : p1 / (144 * B) < (5729 / 100000 : ℝ) ^ 2 := by
    dsimp [B, M2, M3, p1]; norm_num
  have hts_gt : (5727 / 100000 : ℝ) < tstar := by nlinarith
  have hts_lt : tstar < (5729 / 100000 : ℝ) := by nlinarith
  have ht1 : (1 / 18 : ℝ) ≤ tstar := by linarith
  have ht2 : tstar ≤ 1 / 6 := by linarith
  have hts_pos : 0 < tstar := by linarith
  have hts_ne : tstar ≠ 0 := ne_of_gt hts_pos
  set x0 : ℝ := (5 * tstar - 1 / 6) / (2 * tstar)
  have hx0_pos : 0 < x0 := by
    dsimp [x0]; exact div_pos (by linarith) (by linarith)
  have hx0_ne : x0 ≠ 0 := ne_of_gt hx0_pos
  have hx0_lo : (1044 / 1000 : ℝ) < x0 := by
    dsimp [x0]; rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * tstar)]; linarith
  have hx0_hi : x0 < (1046 / 1000 : ℝ) := by
    dsimp [x0]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * tstar)]; linarith
  have hnu2_pos : 0 < (3 * (1 - p1) - (M2 - p1 * x0)) / 2 := by
    have h1 : M2 - p1 * (1044 / 1000) < 3 * (1 - p1) := by dsimp [M2, p1]; norm_num
    nlinarith [hx0_lo, hp1_pos]
  have hnu3_pos : 0 < ((M2 - p1 * x0) - 2 * (1 - p1)) / 3 := by
    have h1 : 2 * (1 - p1) < M2 - p1 * (1046 / 1000) := by dsimp [M2, p1]; norm_num
    nlinarith [hx0_hi, hp1_pos]
  have hN_eq : p1 + 2 * ((3 * (1 - p1) - (M2 - p1 * x0)) / 2) +
      3 * (((M2 - p1 * x0) - 2 * (1 - p1)) / 3) = 1 := by ring
  have hM2_eq : (p1 / x0) * x0 ^ 2 + 4 * ((3 * (1 - p1) - (M2 - p1 * x0)) / 2) +
      9 * (((M2 - p1 * x0) - 2 * (1 - p1)) / 3) = M2 := by
    field_simp [hx0_ne]; ring
  have hM3_eq : (p1 / x0) * x0 ^ 3 + 8 * ((3 * (1 - p1) - (M2 - p1 * x0)) / 2) +
      27 * (((M2 - p1 * x0) - 2 * (1 - p1)) / 3) = M3 := by
    have hB_ts : 144 * tstar ^ 2 * B = p1 := by
      have hB_ne : B ≠ 0 := ne_of_gt hB_pos
      rw [hts_sq]; field_simp [hB_ne]
    have hstep : (p1 / x0) * x0 ^ 3 + 8 * ((3 * (1 - p1) - (M2 - p1 * x0)) / 2) +
        27 * (((M2 - p1 * x0) - 2 * (1 - p1)) / 3) - M3 =
        (p1 - 144 * tstar ^ 2 * B) / (144 * tstar ^ 2) := by
      dsimp only [x0, B]
      field_simp [hx0_ne, hts_ne]
      ring
    rw [hB_ts, sub_self, zero_div] at hstep
    linarith
  have hgap : (5 / 6 - 6 * tstar) + (5 * tstar - 1 / 6) * M2 - tstar * M3 +
      (1 - (5 / 6 - 6 * tstar) - (5 * tstar - 1 / 6) ^ 2 / (4 * tstar)) * p1 =
      p1 + (3 * (1 - p1) - (M2 - p1 * x0)) / 2 + ((M2 - p1 * x0) - 2 * (1 - p1)) / 3 :=
    strassen_primal_gap_identity ht1 hM3_eq
  exact ⟨ht1, ht2, hnu2_pos, hnu3_pos, hN_eq, hM2_eq, hM3_eq, hgap⟩

/-! ## Non-Vacuity Witness on an Actual Complex Hermitian PSD Matrix -/

/-- Witness 5: Non-diagonal complex `2 × 2` Hermitian PSD matrix `H = ![![1, I], ![-I, 2]]`
(eigenvalues `(3 ± √5)/2 > 0`) exercising `hermitian_psd_distinct_zeros_bound` and
`hermitian_psd_trace4_holder_bound`. -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℂ := ![![(1 : ℂ), Complex.I], ![-Complex.I, (2 : ℂ)]]
    let m : Fin 2 → ℕ := ![1, 2]
    let t : ℝ := 1031 / 18000
    ((5 / 6 - 6 * t) * (∑ i : Fin 2, (m i : ℝ)) +
        (5 * t - 1 / 6) * ((H ^ 2).trace).re - t * ((H ^ 3).trace).re +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i : Fin 2, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i : Fin 2, (1 : ℝ)) ∧
    (((H ^ 2).trace).re) ^ 3 ≤ ((H.trace).re) ^ 2 * ((H ^ 4).trace).re := by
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
      simp only [H, dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.star_apply, RCLike.star_def, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      apply Complex.ext <;> simp <;> ring
    rw [hform]
    exact_mod_cast add_nonneg (Complex.normSq_nonneg (x 0 + Complex.I * x 1))
      (Complex.normSq_nonneg (x 1))
  refine ⟨hermitian_psd_distinct_zeros_bound H hH ![1, 2]
      (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> simp [H])
      (by norm_num) (by norm_num),
    hermitian_psd_trace4_holder_bound H hH⟩

end DistinctZeros
