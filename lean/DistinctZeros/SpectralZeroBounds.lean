/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import DistinctZeros.Defs

/-!
# Extended Cubic Schur–Horn Distinct-Zero Bounds, Sharpness, and Multiplicity Tails

Standalone Lean 4 formalization accompanying the manuscript
*A Sharpened Conditional Lower Bound on the Proportion of Distinct Zeros of ζ(s)
via Extended Cubic Schur–Horn Majorization*.

Table-A public theorems proved in this file (exported in `Statement.lean` / `comparator.json`):
- `quarticWindow_distinct_zeros_certificate` (Theorem 1.1 exact rational quartic certificate)
- `cycle_l1_parity_cliff_upper` (Theorem 1.2(i) exact `n`-cycle `ℓ¹` upper bound)
- `quarticWindow_multiplicity_tail_certificates` (Theorem 1.3 zero-mollifier tail certificates)

Table-B known / classical prerequisite formalized for completeness (excluded from `comparator.json`):
- `gini_cubic_symmetry_identity` (symmetry reduction pairing `x³ + (1 - x)³` with Gini 1912)

Internal module lemmas (`schur_horn_distinct_zeros_from_doubly_stochastic`,
`schur_horn_multiplicity_tail_from_doubly_stochastic`, `quarticWindow_M2_exact`,
`quarticWindow_M3_exact`) feed `DistinctZeros/HermitianSpectral.lean`.
-/

namespace DistinctZeros

/-! ## Part 1: Extended Cubic Schur–Horn Distinct-Zero Inequality -/

/-- Internal step: pointwise minorant property `φ_t(x) ≤ -a₂ x² + t x³` on `[0, ∞)`. -/
private lemma cubicMinorant_le_poly {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    cubicMinorant t x ≤ -(5 * t - 1 / 6) * x ^ 2 + t * x ^ 3 := by
  unfold cubicMinorant
  split_ifs with h
  · have hdiff :
        (-(5 * t - 1 / 6) * x ^ 2 + t * x ^ 3) - (-((5 * t - 1 / 6) ^ 2 / (4 * t)) * x) =
          t * x * (x - (5 * t - 1 / 6) / (2 * t)) ^ 2 := by
      field_simp [ne_of_gt ht]
      ring
    have hnonneg : 0 ≤ t * x * (x - (5 * t - 1 / 6) / (2 * t)) ^ 2 := by positivity
    linarith
  · exact le_rfl

/-- Internal step: convexity of `φ_t` on `[0, ∞)` for `t ∈ [1/18, 1/6]` via supporting lines. -/
private lemma cubicMinorant_convex {t x y θ : ℝ}
    (ht1 : 1 / 18 ≤ t) (_ht2 : t ≤ 1 / 6)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cubicMinorant t (θ * x + (1 - θ) * y) ≤
      θ * cubicMinorant t x + (1 - θ) * cubicMinorant t y := by
  have ht : 0 < t := by linarith
  set a2 : ℝ := 5 * t - 1 / 6
  have ha2 : 0 < a2 := by dsimp [a2]; linarith
  set x0 : ℝ := a2 / (2 * t)
  set m : ℝ := -(a2 ^ 2 / (4 * t))
  set z : ℝ := θ * x + (1 - θ) * y
  have hline_le : ∀ u : ℝ, 0 ≤ u → m * u ≤ cubicMinorant t u := by
    intro u hu
    unfold cubicMinorant
    split_ifs with h
    · exact le_rfl
    · have hdiff : (-a2 * u ^ 2 + t * u ^ 3) - m * u = t * u * (u - x0) ^ 2 := by
        dsimp [m, x0, a2]
        field_simp [ne_of_gt ht]
        ring
      have hnonneg : 0 ≤ t * u * (u - x0) ^ 2 := by positivity
      change m * u ≤ -a2 * u ^ 2 + t * u ^ 3
      linarith
  by_cases hz : z ≤ x0
  · have hφz : cubicMinorant t z = m * z := by
      unfold cubicMinorant
      exact ite_eq_left hz
    rw [hφz]
    have hmx : m * x ≤ cubicMinorant t x := hline_le x hx
    have hmy : m * y ≤ cubicMinorant t y := hline_le y hy
    have hlin : m * z = θ * (m * x) + (1 - θ) * (m * y) := by dsimp [z]; ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hmx hθ0)
      (mul_le_mul_of_nonneg_left hmy (sub_nonneg.mpr hθ1))
  · push Not at hz
    set gz : ℝ := -a2 * z ^ 2 + t * z ^ 3
    set gpz : ℝ := -2 * a2 * z + 3 * t * z ^ 2
    have hφz : cubicMinorant t z = gz := by
      unfold cubicMinorant
      exact ite_eq_right (not_le.mpr hz)
    have hsupp : ∀ u : ℝ, 0 ≤ u → gz + gpz * (u - z) ≤ cubicMinorant t u := by
      intro u hu
      have hpoly_supp : ∀ w : ℝ, x0 ≤ w → gz + gpz * (w - z) ≤ -a2 * w ^ 2 + t * w ^ 3 := by
        intro w hw
        have hid :
            (-a2 * w ^ 2 + t * w ^ 3) - (gz + gpz * (w - z)) =
              (w - z) ^ 2 * (t * (w + 2 * z) - a2) := by
          dsimp [gz, gpz]; ring
        have htx0 : 2 * t * x0 = a2 := by
          dsimp [x0]
          field_simp [ne_of_gt ht]
        have hpos_fac : 0 ≤ t * (w + 2 * z) - a2 := by nlinarith
        have hnonneg : 0 ≤ (w - z) ^ 2 * (t * (w + 2 * z) - a2) := by positivity
        linarith
      unfold cubicMinorant
      split_ifs with h
      · have hx0_val : m * x0 = -a2 * x0 ^ 2 + t * x0 ^ 3 := by
          dsimp [m, x0]
          field_simp [ne_of_gt ht]
          ring
        have hgpz_ge_m : m ≤ gpz := by
          have hid : gpz - m = (z - x0) * (3 * t * (z + x0) - 2 * a2) := by
            dsimp [gpz, m, x0]
            field_simp [ne_of_gt ht]
            ring
          have htx0 : 2 * t * x0 = a2 := by
            dsimp [x0]
            field_simp [ne_of_gt ht]
          have hfac : 0 ≤ 3 * t * (z + x0) - 2 * a2 := by nlinarith
          have hnonneg : 0 ≤ (z - x0) * (3 * t * (z + x0) - 2 * a2) := by nlinarith
          linarith
        have hat_x0 : gz + gpz * (x0 - z) ≤ m * x0 := by
          rw [hx0_val]
          exact hpoly_supp x0 le_rfl
        change gz + gpz * (u - z) ≤ m * u
        have hu_le : u ≤ x0 := h
        nlinarith
      · exact hpoly_supp u (le_of_not_ge h)
    have hux := hsupp x hx
    have huy := hsupp y hy
    have hcomb : θ * (gz + gpz * (x - z)) + (1 - θ) * (gz + gpz * (y - z)) = gz := by
      dsimp [z]; ring
    rw [hφz, ← hcomb]
    exact add_le_add (mul_le_mul_of_nonneg_left hux hθ0)
      (mul_le_mul_of_nonneg_left huy (sub_nonneg.mpr hθ1))

/-- Internal step: discrete multiplicity certificate `a₁ m - φ_t(m) + c₁(t) 1_{m=1} ≤ 1`. -/
private lemma extended_cubic_integer_bound {t : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (m : ℕ) (hm : 1 ≤ m) :
    (5 / 6 - 6 * t) * (m : ℝ) - cubicMinorant t (m : ℝ) +
        (if m = 1 then 1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t) else 0) ≤ 1 := by
  have ht : 0 < t := by linarith
  have hx0_lo : 1 ≤ (5 * t - 1 / 6) / (2 * t) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
    linarith
  have hx0_hi : (5 * t - 1 / 6) / (2 * t) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
    linarith
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, mul_one, ↓reduceIte]
    unfold cubicMinorant
    rw [ite_eq_left hx0_lo]
    ring_nf
    exact le_rfl
  · have hm2 : 2 ≤ m := by omega
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    simp only [hm1, ↓reduceIte, add_zero]
    have hφm : cubicMinorant t (m : ℝ) = -(5 * t - 1 / 6) * (m : ℝ) ^ 2 + t * (m : ℝ) ^ 3 := by
      unfold cubicMinorant
      split_ifs with h
      · have hm_eq : (m : ℝ) = (5 * t - 1 / 6) / (2 * t) := le_antisymm h (hx0_hi.trans hm2r)
        have hdiff :
            (-(5 * t - 1 / 6) * (m : ℝ) ^ 2 + t * (m : ℝ) ^ 3) -
                (-((5 * t - 1 / 6) ^ 2 / (4 * t)) * (m : ℝ)) =
              t * (m : ℝ) * ((m : ℝ) - (5 * t - 1 / 6) / (2 * t)) ^ 2 := by
          field_simp [ne_of_gt ht]
          ring
        rw [hm_eq, sub_self, zero_pow (by norm_num), mul_zero] at hdiff
        rw [hm_eq]
        linarith
      · rfl
    rw [hφm]
    have hfac :
        1 - ((5 / 6 - 6 * t) * (m : ℝ) - (-(5 * t - 1 / 6) * (m : ℝ) ^ 2 + t * (m : ℝ) ^ 3)) =
          ((m : ℝ) - 2) * ((m : ℝ) - 3) * (t * (m : ℝ) + 1 / 6) := by
      ring
    have hprod_nonneg : 0 ≤ ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
      by_cases hm_eq2 : m = 2
      · subst hm_eq2; norm_num
      · have hm3 : 3 ≤ m := by omega
        have hm3r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        nlinarith
    have hlin_pos : 0 ≤ t * (m : ℝ) + 1 / 6 := by positivity
    have hnonneg : 0 ≤ ((m : ℝ) - 2) * ((m : ℝ) - 3) * (t * (m : ℝ) + 1 / 6) :=
      mul_nonneg hprod_nonneg hlin_pos
    linarith

/-- Internal step: finite-sum extended cubic distinct-zero lower bound. -/
private lemma extended_cubic_schur_horn_distinct_zeros {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 1 ≤ m i) {t M2 M3 : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (hschur : ∑ i ∈ s, cubicMinorant t (m i : ℝ) ≤ -(5 * t - 1 / 6) * M2 + t * M3) :
    (5 / 6 - 6 * t) * (∑ i ∈ s, (m i : ℝ)) + (5 * t - 1 / 6) * M2 - t * M3 +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i ∈ s, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i ∈ s, (1 : ℝ) := by
  set a1 : ℝ := 5 / 6 - 6 * t
  set c1 : ℝ := 1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)
  have hsum :
      ∑ i ∈ s, (a1 * (m i : ℝ) - cubicMinorant t (m i : ℝ) +
          (if m i = 1 then c1 else 0)) ≤
        ∑ _i ∈ s, (1 : ℝ) :=
    Finset.sum_le_sum fun i hi => extended_cubic_integer_bound ht1 ht2 (m i) (hm i hi)
  have hsplit :
      ∑ i ∈ s, (a1 * (m i : ℝ) - cubicMinorant t (m i : ℝ) +
          (if m i = 1 then c1 else 0)) =
        (∑ i ∈ s, a1 * (m i : ℝ)) - (∑ i ∈ s, cubicMinorant t (m i : ℝ)) +
          (∑ i ∈ s, if m i = 1 then c1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm1 : ∑ i ∈ s, a1 * (m i : ℝ) = a1 * (∑ i ∈ s, (m i : ℝ)) := by
    rw [Finset.mul_sum]
  have hterm3 :
      ∑ i ∈ s, (if m i = 1 then c1 else 0) =
        c1 * (∑ i ∈ s, if m i = 1 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hsplit, hterm1, hterm3] at hsum
  linarith

/-- Internal step: doubly-stochastic Jensen / Karamata trace inequality for `φ_t`. -/
private lemma schur_horn_cubicMinorant_bound {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (P : ι → κ → ℝ) (m_val : ι → ℝ) (lam : κ → ℝ) {t : ℝ}
    (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, m_val i = ∑ j ∈ u, P i j * lam j) :
    ∑ i ∈ s, cubicMinorant t (m_val i) ≤
      -(5 * t - 1 / 6) * (∑ j ∈ u, lam j ^ 2) + t * (∑ j ∈ u, lam j ^ 3) := by
  have ht : 0 < t := by linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (cubicMinorant t) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hbe : b = 1 - a := by linarith
    subst hbe
    have ha1 : a ≤ 1 := by linarith
    simpa [smul_eq_mul] using cubicMinorant_convex ht1 ht2 hx hy ha ha1
  have hrow_le : ∀ i ∈ s,
      cubicMinorant t (m_val i) ≤ ∑ j ∈ u, P i j * cubicMinorant t (lam j) := by
    intro i hi
    rw [hdiag i hi]
    simpa [smul_eq_mul] using
      hconv.map_sum_le (t := u) (w := P i) (p := lam)
        (fun j hj => hP_nn i hi j hj) (hP_row i hi) (fun j hj => hlam j hj)
  have hsum1 :
      ∑ i ∈ s, cubicMinorant t (m_val i) ≤
        ∑ i ∈ s, ∑ j ∈ u, P i j * cubicMinorant t (lam j) :=
    Finset.sum_le_sum hrow_le
  have hswap :
      ∑ i ∈ s, ∑ j ∈ u, P i j * cubicMinorant t (lam j) =
        ∑ j ∈ u, cubicMinorant t (lam j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, hP_col j hj, one_mul]
  have hpoly :
      ∑ j ∈ u, cubicMinorant t (lam j) ≤
        ∑ j ∈ u, (-(5 * t - 1 / 6) * lam j ^ 2 + t * lam j ^ 3) :=
    Finset.sum_le_sum fun j hj => cubicMinorant_le_poly ht (hlam j hj)
  have hsplit :
      ∑ j ∈ u, (-(5 * t - 1 / 6) * lam j ^ 2 + t * lam j ^ 3) =
        -(5 * t - 1 / 6) * (∑ j ∈ u, lam j ^ 2) + t * (∑ j ∈ u, lam j ^ 3) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Internal module helper: doubly-stochastic distinct-zero bound feeding
`hermitian_psd_distinct_zeros_bound` in `DistinctZeros/HermitianSpectral.lean`. -/
lemma schur_horn_distinct_zeros_from_doubly_stochastic {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (P : ι → κ → ℝ) (m : ι → ℕ) (lam : κ → ℝ) {t : ℝ}
    (hm : ∀ i ∈ s, 1 ≤ m i) (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, (m i : ℝ) = ∑ j ∈ u, P i j * lam j) :
    (5 / 6 - 6 * t) * (∑ i ∈ s, (m i : ℝ)) +
        (5 * t - 1 / 6) * (∑ j ∈ u, lam j ^ 2) - t * (∑ j ∈ u, lam j ^ 3) +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i ∈ s, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i ∈ s, (1 : ℝ) :=
  extended_cubic_schur_horn_distinct_zeros s m hm ht1 ht2
    (schur_horn_cubicMinorant_bound s u P (fun i => (m i : ℝ)) lam ht1 ht2
      hP_nn hP_row hP_col hlam hdiag)

/-! ## Part 2: Exact-Rational Quartic Window & Direct `intervalIntegral` Moments -/

/-- Internal step: strict positivity `ψ(s) ≥ 843 / 1069 > 0` on `[-1/2, 1/2]`. -/
private lemma quarticWindow_ge_lower {s : ℝ} (hs1 : -(1 / 2 : ℝ) ≤ s) (hs2 : s ≤ 1 / 2) :
    (843 / 1069 : ℝ) ≤ quarticWindow s := by
  unfold quarticWindow
  have hu_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hu_le : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hfac :
      (100 - 149 * s ^ 2 + 120 * s ^ 4) - 281 / 4 = (1 / 4 - s ^ 2) * (119 - 120 * s ^ 2) := by
    ring
  have hprod : 0 ≤ (1 / 4 - s ^ 2) * (119 - 120 * s ^ 2) := by nlinarith
  linarith

private lemma integral_eq_of_hasDerivAt_all {a b : ℝ} {f F : ℝ → ℝ}
    (hf : Continuous f) (hF : ∀ x : ℝ, HasDerivAt F (f x) x) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable a b)

private lemma hd_cmul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => c * t ^ n) (c * ((n : ℝ) * x ^ (n - 1))) x :=
  HasDerivAt.const_mul c (hasDerivAt_pow n x)

private lemma hd_cmul_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c * t) c x := by
  simpa using HasDerivAt.const_mul c (hasDerivAt_id x)

private lemma integral_quarticWindow (a b : ℝ) :
    ∫ v in a..b, quarticWindow v =
      ((288 / 1069 : ℝ) * b ^ 5 + (-596 / 1069 : ℝ) * b ^ 3 + (1200 / 1069 : ℝ) * b) -
      ((288 / 1069 : ℝ) * a ^ 5 + (-596 / 1069 : ℝ) * a ^ 3 + (1200 / 1069 : ℝ) * a) := by
  let F : ℝ → ℝ := fun v =>
    (288 / 1069 : ℝ) * v ^ 5 + (-596 / 1069 : ℝ) * v ^ 3 + (1200 / 1069 : ℝ) * v
  have hF : ∀ v : ℝ, HasDerivAt F (quarticWindow v) v := by
    intro v
    have hd := ((hd_cmul_pow (288 / 1069) 5 v).add (hd_cmul_pow (-596 / 1069) 3 v)).add
      (hd_cmul_id (1200 / 1069) v)
    refine hd.congr_deriv ?_
    unfold quarticWindow; norm_num; ring
  exact integral_eq_of_hasDerivAt_all (by unfold quarticWindow; fun_prop) hF

private lemma integral_quarticWindow_sq (a b : ℝ) :
    ∫ v in a..b, (quarticWindow v) ^ 2 =
      ((230400 / 1142761 : ℝ) * b ^ 9 + (-5149440 / 7999327 : ℝ) * b ^ 7 +
       (6652944 / 5713805 : ℝ) * b ^ 5 + (-1430400 / 1142761 : ℝ) * b ^ 3 +
       (1440000 / 1142761 : ℝ) * b) -
      ((230400 / 1142761 : ℝ) * a ^ 9 + (-5149440 / 7999327 : ℝ) * a ^ 7 +
       (6652944 / 5713805 : ℝ) * a ^ 5 + (-1430400 / 1142761 : ℝ) * a ^ 3 +
       (1440000 / 1142761 : ℝ) * a) := by
  let F : ℝ → ℝ := fun v =>
    (230400 / 1142761 : ℝ) * v ^ 9 + (-5149440 / 7999327 : ℝ) * v ^ 7 +
    (6652944 / 5713805 : ℝ) * v ^ 5 + (-1430400 / 1142761 : ℝ) * v ^ 3 +
    (1440000 / 1142761 : ℝ) * v
  have hF : ∀ v : ℝ, HasDerivAt F ((quarticWindow v) ^ 2) v := by
    intro v
    have hd := ((((hd_cmul_pow (230400 / 1142761) 9 v).add
      (hd_cmul_pow (-5149440 / 7999327) 7 v)).add
      (hd_cmul_pow (6652944 / 5713805) 5 v)).add
      (hd_cmul_pow (-1430400 / 1142761) 3 v)).add
      (hd_cmul_id (1440000 / 1142761) v)
    refine hd.congr_deriv ?_
    unfold quarticWindow; norm_num; ring
  exact integral_eq_of_hasDerivAt_all (f := fun v => (quarticWindow v) ^ 2)
    (by unfold quarticWindow; fun_prop) hF

/-- Internal step: exact normalization `∫_{-1/2}^{1/2} ψ(s) ds = 1`. -/
private lemma quarticWindow_integral_eq_one :
    ∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), quarticWindow s = 1 := by
  rw [integral_quarticWindow]; norm_num

/-- **Table B (Known / Classical Completeness — Gini 1912 Symmetry Reduction):**
For any continuous function `F : ℝ → ℝ` satisfying `F (1 - r) = 1 - F r`,
`4 ∫₀¹ F(r)³ dr + 6 ∫₀¹ F(r)(1 - F(r)) dr = 2`. Paired with Gini's (1912) identity
`∫₀¹ F(r)(1 - F(r)) dr = (1/2) J₂(ψ)`, this yields the three-point cancellation in Section 3.
Formalized for completeness; excluded from Table A and `comparator.json`. -/
theorem gini_cubic_symmetry_identity (F : ℝ → ℝ) (hF_cont : Continuous F)
    (hF_sym : ∀ r : ℝ, F (1 - r) = 1 - F r) :
    4 * (∫ r in (0 : ℝ)..1, F r ^ 3) + 6 * (∫ r in (0 : ℝ)..1, F r * (1 - F r)) = 2 := by
  have hsym_int : ∫ r in (0 : ℝ)..1, (1 - F r) ^ 3 = ∫ r in (0 : ℝ)..1, F r ^ 3 := by
    have h1 : ∫ r in (0 : ℝ)..1, F (1 - r) ^ 3 = ∫ r in (0 : ℝ)..1, F r ^ 3 := by
      simpa using intervalIntegral.integral_comp_sub_left (fun r => F r ^ 3) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa [hF_sym] using h1
  have hint1 : IntervalIntegrable (fun r : ℝ => F r ^ 3) MeasureTheory.volume 0 1 :=
    (hF_cont.pow 3).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun r : ℝ => (1 - F r) ^ 3) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub hF_cont).pow 3).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun r : ℝ => F r * (1 - F r)) MeasureTheory.volume 0 1 :=
    (hF_cont.mul (continuous_const.sub hF_cont)).intervalIntegrable 0 1
  have hsum :
      (∫ r in (0 : ℝ)..1, F r ^ 3) + (∫ r in (0 : ℝ)..1, (1 - F r) ^ 3) =
        ∫ r in (0 : ℝ)..1, (1 - 3 * (F r * (1 - F r))) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  have hrhs :
      ∫ r in (0 : ℝ)..1, (1 - 3 * (F r * (1 - F r))) =
        1 - 3 * (∫ r in (0 : ℝ)..1, F r * (1 - F r)) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) (hint3.const_mul 3),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    norm_num
  linarith

/-- Elementary even-symmetry reduction `∫_{-a}^{a} f = 2 ∫_0^a f`. -/
private lemma even_intervalIntegral_symm {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ x, f (-x) = f x) (a : ℝ) :
    ∫ s in (-a)..a, f s = 2 * ∫ s in (0 : ℝ)..a, f s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-a) 0) (hf.intervalIntegrable 0 a)]
  have hneg : ∫ s in (-a)..(0 : ℝ), f s = ∫ s in (0 : ℝ)..a, f s := by
    have h1 := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := a)
    simp only [neg_zero, heven] at h1
    exact h1.symm
  linarith

/-- Elementary even-quadrant reduction of the 2D pairwise-distance integral
`∫_{-1/2}^{1/2} ∫_{-1/2}^{1/2} |u - v| f(u) g(v) dv du` to the nested 1D integral
`4 ∫_0^{1/2} f(u) (u ∫_0^u g(v) dv + ∫_u^{1/2} v g(v) dv) du` for continuous even `f, g`. -/
private lemma even_double_abs_diff_integral {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfe : ∀ x, f (-x) = f x) (hge : ∀ x, g (-x) = g x) :
    ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * f u * g v =
    4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u *
      (u * (∫ v in (0 : ℝ)..u, g v) + ∫ v in u..(1 / 2 : ℝ), v * g v) := by
  let H : ℝ → ℝ := fun u => ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * g v
  let R : ℝ → ℝ := fun u => 2 * (u * (∫ v in (0 : ℝ)..u, g v) + ∫ v in u..(1 / 2 : ℝ), v * g v)
  have hfactor : ∀ u : ℝ,
      (∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * f u * g v) = f u * H u := by
    intro u
    have heq : (fun v : ℝ => |u - v| * f u * g v) = (fun v : ℝ => f u * (|u - v| * g v)) := by
      funext v; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hHeven : ∀ u : ℝ, H (-u) = H u := by
    intro u
    dsimp only [H]
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun v => |-u - v| * g v) (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [neg_neg, hge] at h1
    have h2 : (fun v : ℝ => |-u - -v| * g v) = (fun v : ℝ => |u - v| * g v) := by
      funext v
      have : |-u - -v| = |u - v| := by
        rw [show -u - -v = -(u - v) by ring, abs_neg]
      rw [this]
    rw [h2] at h1
    exact h1.symm
  have hH_pos : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → H u = R u := by
    intro u hu0 hu1
    dsimp only [H, R]
    have hc_sub : Continuous (fun v : ℝ => |u - v| * g v) :=
      ((continuous_const.sub continuous_id).abs).mul hg
    have hc_add : Continuous (fun v : ℝ => |u + v| * g v) :=
      ((continuous_const.add continuous_id).abs).mul hg
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_sub.intervalIntegrable (-(1 / 2)) 0) (hc_sub.intervalIntegrable 0 (1 / 2))]
    have hneg : ∫ v in (-(1 / 2 : ℝ))..(0 : ℝ), |u - v| * g v =
        ∫ v in (0 : ℝ)..(1 / 2 : ℝ), |u + v| * g v := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun v => |u - v| * g v) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      simp only [neg_zero, sub_neg_eq_add, hge] at h1
      exact h1.symm
    rw [hneg, ← intervalIntegral.integral_add
      (hc_add.intervalIntegrable 0 (1 / 2)) (hc_sub.intervalIntegrable 0 (1 / 2))]
    have hcomb : Continuous (fun v : ℝ => |u + v| * g v + |u - v| * g v) := hc_add.add hc_sub
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcomb.intervalIntegrable 0 u) (hcomb.intervalIntegrable u (1 / 2))]
    have hpart1 : ∫ v in (0 : ℝ)..u, (|u + v| * g v + |u - v| * g v) =
        2 * u * ∫ v in (0 : ℝ)..u, g v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hu0] at hv
      have hv0 : 0 ≤ v := hv.1
      have hvu : v ≤ u := hv.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    have hpart2 : ∫ v in u..(1 / 2 : ℝ), (|u + v| * g v + |u - v| * g v) =
        2 * ∫ v in u..(1 / 2 : ℝ), v * g v := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hu1] at hv
      have huv : u ≤ v := hv.1
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    rw [hpart1, hpart2]; ring
  have hR_cont : Continuous R := by
    have h1 : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..u, g v) :=
      intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
    have h2 : Continuous (fun u : ℝ => ∫ v in u..(1 / 2 : ℝ), v * g v) := by
      have h2' : Continuous (fun u : ℝ => ∫ v in (1 / 2 : ℝ)..u, v * g v) :=
        intervalIntegral.continuous_primitive
          (fun a b => (continuous_id.mul hg).intervalIntegrable a b) (1 / 2)
      have heq : (fun u : ℝ => ∫ v in u..(1 / 2 : ℝ), v * g v) =
          fun u => -(∫ v in (1 / 2 : ℝ)..u, v * g v) := by
        funext u; exact intervalIntegral.integral_symm (1 / 2) u
      rw [heq]; exact h2'.neg
    dsimp only [R]
    exact continuous_const.mul ((continuous_id.mul h1).add h2)
  have hH_eq_abs : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), H u = R |u| := by
    intro u hu
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]; exact hH_pos u hu0 hu.2
    · rw [abs_of_nonpos hu0, ← hHeven u]; exact hH_pos (-u) (by linarith) (by linarith [hu.1])
  have hH_contOn : ContinuousOn (fun u => f u * H u) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) := by
    refine (hf.mul (hR_cont.comp continuous_abs)).continuousOn.congr fun u hu => ?_
    rw [hH_eq_abs u hu]; rfl
  have hH_int_neg : IntervalIntegrable (fun u => f u * H u) MeasureTheory.volume (-(1 / 2 : ℝ)) 0 := by
    refine (hH_contOn.mono ?_).intervalIntegrable_of_Icc (by norm_num)
    intro x hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hH_int_pos : IntervalIntegrable (fun u => f u * H u) MeasureTheory.volume 0 (1 / 2 : ℝ) := by
    refine (hH_contOn.mono ?_).intervalIntegrable_of_Icc (by norm_num)
    intro x hx; exact ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1, hx.2⟩
  simp_rw [hfactor]
  rw [← intervalIntegral.integral_add_adjacent_intervals hH_int_neg hH_int_pos]
  have hneg_outer : ∫ u in (-(1 / 2 : ℝ))..(0 : ℝ), f u * H u =
      ∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u * H u := by
    have h1 := intervalIntegral.integral_comp_neg
      (f := fun u => f u * H u) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [neg_zero, hfe, hHeven] at h1
    exact h1.symm
  rw [hneg_outer]
  have hpos_outer : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u * H u =
      2 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u *
        (u * (∫ v in (0 : ℝ)..u, g v) + ∫ v in u..(1 / 2 : ℝ), v * g v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    rw [hH_pos u hu.1 hu.2]
    dsimp only [R]; ring
  rw [hpos_outer]; ring

private lemma quarticWindow_even (x : ℝ) : quarticWindow (-x) = quarticWindow x := by
  unfold quarticWindow; ring

/-- Internal module helper: exact second-moment 2D integral `M₂(ψ) = 584322118 / 439962985`. -/
lemma quarticWindow_M2_exact :
    (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * quarticWindow v) =
      (584322118 / 439962985 : ℝ) := by
  have hcont_w : Continuous quarticWindow := by unfold quarticWindow; fun_prop
  rw [even_intervalIntegral_symm (f := fun s => (quarticWindow s) ^ 2)
      (by fun_prop) (fun x => by rw [quarticWindow_even]) (1 / 2),
    even_double_abs_diff_integral hcont_w hcont_w quarticWindow_even quarticWindow_even]
  have hI2 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 2 = 40423863 / 79993270 := by
    rw [integral_quarticWindow_sq]; norm_num
  have hA1 : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, quarticWindow v =
      (288 / 1069 : ℝ) * u ^ 5 + (-596 / 1069 : ℝ) * u ^ 3 + (1200 / 1069 : ℝ) * u := by
    intro u; rw [integral_quarticWindow]; ring
  have hB1 : ∀ u : ℝ, ∫ v in u..(1 / 2 : ℝ), v * quarticWindow v =
      (240 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 6 - u ^ 6) +
      (-447 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 4 - u ^ 4) +
      (600 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2) := by
    intro u
    let F : ℝ → ℝ := fun v =>
      (240 / 1069 : ℝ) * v ^ 6 + (-447 / 1069 : ℝ) * v ^ 4 + (600 / 1069 : ℝ) * v ^ 2
    have hF : ∀ v : ℝ, HasDerivAt F (v * quarticWindow v) v := by
      intro v
      have hd := ((hd_cmul_pow (240 / 1069) 6 v).add (hd_cmul_pow (-447 / 1069) 4 v)).add
        (hd_cmul_pow (600 / 1069) 2 v)
      refine hd.congr_deriv ?_
      unfold quarticWindow; norm_num; ring
    rw [integral_eq_of_hasDerivAt_all (f := fun v => v * quarticWindow v)
      (by unfold quarticWindow; fun_prop) hF]
    dsimp only [F]; ring
  have hJ2 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
      (u * (∫ v in (0 : ℝ)..u, quarticWindow v) +
        ∫ v in u..(1 / 2 : ℝ), v * quarticWindow v) = 3990275 / 50281484 := by
    simp_rw [hA1, hB1]
    let F : ℝ → ℝ := fun u =>
      (69120 / 12570371 : ℝ) * u ^ 11 + (-33376 / 1142761 : ℝ) * u ^ 9 +
      (169716 / 1142761 : ℝ) * u ^ 7 + (-214086 / 1142761 : ℝ) * u ^ 5 +
      (660063 / 4571044 : ℝ) * u ^ 3 + (150975 / 1142761 : ℝ) * u
    have hF : ∀ u : ℝ, HasDerivAt F
        (quarticWindow u *
          (u * ((288 / 1069 : ℝ) * u ^ 5 + (-596 / 1069 : ℝ) * u ^ 3 + (1200 / 1069 : ℝ) * u) +
            ((240 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 6 - u ^ 6) +
             (-447 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 4 - u ^ 4) +
             (600 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2)))) u := by
      intro u
      have hd := (((((hd_cmul_pow (69120 / 12570371) 11 u).add
        (hd_cmul_pow (-33376 / 1142761) 9 u)).add
        (hd_cmul_pow (169716 / 1142761) 7 u)).add
        (hd_cmul_pow (-214086 / 1142761) 5 u)).add
        (hd_cmul_pow (660063 / 4571044) 3 u)).add
        (hd_cmul_id (150975 / 1142761) u)
      refine hd.congr_deriv ?_
      unfold quarticWindow; norm_num; ring
    have hcont : Continuous (fun u : ℝ => quarticWindow u *
        (u * ((288 / 1069 : ℝ) * u ^ 5 + (-596 / 1069 : ℝ) * u ^ 3 + (1200 / 1069 : ℝ) * u) +
          ((240 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 6 - u ^ 6) +
           (-447 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 4 - u ^ 4) +
           (600 / 1069 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2)))) := by
      unfold quarticWindow; fun_prop
    rw [integral_eq_of_hasDerivAt_all hcont hF]
    dsimp only [F]; norm_num
  rw [hI2, hJ2]; norm_num

/-- Internal module helper: exact third-moment 2D integral `M₃(ψ) = 12050710340847 / 6114165602545`. -/
lemma quarticWindow_M3_exact :
    (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * (quarticWindow v) ^ 2) =
      (12050710340847 / 6114165602545 : ℝ) := by
  have hcont_w : Continuous quarticWindow := by unfold quarticWindow; fun_prop
  rw [even_intervalIntegral_symm (f := fun s => (quarticWindow s) ^ 3)
      (by fun_prop) (fun x => by rw [quarticWindow_even]) (1 / 2),
    even_double_abs_diff_integral (f := quarticWindow) (g := fun v => (quarticWindow v) ^ 2)
      hcont_w (by fun_prop) quarticWindow_even (fun x => by rw [quarticWindow_even])]
  have hI3 : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 3 =
      1261366809561 / 2445666241018 := by
    let F : ℝ → ℝ := fun s =>
      (2985984000 / 15880949617 : ℝ) * s ^ 13 + (-11122790400 / 13437726599 : ℝ) * s ^ 11 +
      (2363973120 / 1221611509 : ℝ) * s ^ 9 + (-24254119872 / 8551280563 : ℝ) * s ^ 7 +
      (3545959680 / 1221611509 : ℝ) * s ^ 5 + (-2574720000 / 1221611509 : ℝ) * s ^ 3 +
      (1728000000 / 1221611509 : ℝ) * s
    have hF : ∀ s : ℝ, HasDerivAt F ((quarticWindow s) ^ 3) s := by
      intro s
      have hd := ((((((hd_cmul_pow (2985984000 / 15880949617) 13 s).add
        (hd_cmul_pow (-11122790400 / 13437726599) 11 s)).add
        (hd_cmul_pow (2363973120 / 1221611509) 9 s)).add
        (hd_cmul_pow (-24254119872 / 8551280563) 7 s)).add
        (hd_cmul_pow (3545959680 / 1221611509) 5 s)).add
        (hd_cmul_pow (-2574720000 / 1221611509) 3 s)).add
        (hd_cmul_id (1728000000 / 1221611509) s)
      refine hd.congr_deriv ?_
      unfold quarticWindow; norm_num; ring
    rw [integral_eq_of_hasDerivAt_all (f := fun s => (quarticWindow s) ^ 3)
      (by unfold quarticWindow; fun_prop) hF]
    dsimp only [F]; norm_num
  have hA2 : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, (quarticWindow v) ^ 2 =
      (230400 / 1142761 : ℝ) * u ^ 9 + (-5149440 / 7999327 : ℝ) * u ^ 7 +
      (6652944 / 5713805 : ℝ) * u ^ 5 + (-1430400 / 1142761 : ℝ) * u ^ 3 +
      (1440000 / 1142761 : ℝ) * u := by
    intro u; rw [integral_quarticWindow_sq]; ring
  have hB2 : ∀ u : ℝ, ∫ v in u..(1 / 2 : ℝ), v * (quarticWindow v) ^ 2 =
      (207360 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 10 - u ^ 10) +
      (-643680 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 8 - u ^ 8) +
      (1108824 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 6 - u ^ 6) +
      (-1072800 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 4 - u ^ 4) +
      (720000 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2) := by
    intro u
    let F : ℝ → ℝ := fun v =>
      (207360 / 1142761 : ℝ) * v ^ 10 + (-643680 / 1142761 : ℝ) * v ^ 8 +
      (1108824 / 1142761 : ℝ) * v ^ 6 + (-1072800 / 1142761 : ℝ) * v ^ 4 +
      (720000 / 1142761 : ℝ) * v ^ 2
    have hF : ∀ v : ℝ, HasDerivAt F (v * (quarticWindow v) ^ 2) v := by
      intro v
      have hd := ((((hd_cmul_pow (207360 / 1142761) 10 v).add
        (hd_cmul_pow (-643680 / 1142761) 8 v)).add
        (hd_cmul_pow (1108824 / 1142761) 6 v)).add
        (hd_cmul_pow (-1072800 / 1142761) 4 v)).add
        (hd_cmul_pow (720000 / 1142761) 2 v)
      refine hd.congr_deriv ?_
      unfold quarticWindow; norm_num; ring
    rw [integral_eq_of_hasDerivAt_all (f := fun v => v * (quarticWindow v) ^ 2)
      (by unfold quarticWindow; fun_prop) hF]
    dsimp only [F]; ring
  have hJ3 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
      (u * (∫ v in (0 : ℝ)..u, (quarticWindow v) ^ 2) +
        ∫ v in u..(1 / 2 : ℝ), v * (quarticWindow v) ^ 2) =
      1914625431014 / 24456662410180 := by
    simp_rw [hA2, hB2]
    let F : ℝ → ℝ := fun u =>
      (2211840 / 1221611509 : ℝ) * u ^ 15 + (-1215267840 / 111166647319 : ℝ) * u ^ 13 +
      (3579825024 / 94064086193 : ℝ) * u ^ 11 + (-3973684576 / 42756402815 : ℝ) * u ^ 9 +
      (1942306560 / 8551280563 : ℝ) * u ^ 7 + (-306442512 / 1221611509 : ℝ) * u ^ 5 +
      (211733754 / 1221611509 : ℝ) * u ^ 3 + (153556200 / 1221611509 : ℝ) * u
    have hF : ∀ u : ℝ, HasDerivAt F
        (quarticWindow u *
          (u * ((230400 / 1142761 : ℝ) * u ^ 9 + (-5149440 / 7999327 : ℝ) * u ^ 7 +
                (6652944 / 5713805 : ℝ) * u ^ 5 + (-1430400 / 1142761 : ℝ) * u ^ 3 +
                (1440000 / 1142761 : ℝ) * u) +
            ((207360 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 10 - u ^ 10) +
             (-643680 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 8 - u ^ 8) +
             (1108824 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 6 - u ^ 6) +
             (-1072800 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 4 - u ^ 4) +
             (720000 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2)))) u := by
      intro u
      have hd := (((((((hd_cmul_pow (2211840 / 1221611509) 15 u).add
        (hd_cmul_pow (-1215267840 / 111166647319) 13 u)).add
        (hd_cmul_pow (3579825024 / 94064086193) 11 u)).add
        (hd_cmul_pow (-3973684576 / 42756402815) 9 u)).add
        (hd_cmul_pow (1942306560 / 8551280563) 7 u)).add
        (hd_cmul_pow (-306442512 / 1221611509) 5 u)).add
        (hd_cmul_pow (211733754 / 1221611509) 3 u)).add
        (hd_cmul_id (153556200 / 1221611509) u)
      refine hd.congr_deriv ?_
      unfold quarticWindow; norm_num; ring
    have hcont : Continuous (fun u : ℝ => quarticWindow u *
        (u * ((230400 / 1142761 : ℝ) * u ^ 9 + (-5149440 / 7999327 : ℝ) * u ^ 7 +
              (6652944 / 5713805 : ℝ) * u ^ 5 + (-1430400 / 1142761 : ℝ) * u ^ 3 +
              (1440000 / 1142761 : ℝ) * u) +
          ((207360 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 10 - u ^ 10) +
           (-643680 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 8 - u ^ 8) +
           (1108824 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 6 - u ^ 6) +
           (-1072800 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 4 - u ^ 4) +
           (720000 / 1142761 : ℝ) * ((1 / 2 : ℝ) ^ 2 - u ^ 2)))) := by
      unfold quarticWindow; fun_prop
    rw [integral_eq_of_hasDerivAt_all hcont hF]
    dsimp only [F]; norm_num
  rw [hI3, hJ3]; norm_num

/-- **Table A (Theorem 1.1 Exact-Rational Quartic Window Certificate):**
Certifies admissibility (`ψ(s) ≥ 843 / 1069` on `[-1/2, 1/2]` and `∫_{-1/2}^{1/2} ψ = 1`),
exact `intervalIntegral` moments `M₂(ψ) = 584322118 / 439962985` and
`M₃(ψ) = 12050710340847 / 6114165602545`, and the headline lower bound `> 0.85492571`
at `t = 1031 / 18000` with Xu's `p₁ = 7127406684 / 10^10`. -/
theorem quarticWindow_distinct_zeros_certificate :
    (∀ s : ℝ, -(1 / 2 : ℝ) ≤ s → s ≤ 1 / 2 → (843 / 1069 : ℝ) ≤ quarticWindow s) ∧
    (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), quarticWindow s = 1) ∧
    let t : ℝ := 1031 / 18000
    let a1 : ℝ := 5 / 6 - 6 * t
    let a2 : ℝ := 5 * t - 1 / 6
    let c1 : ℝ := 1 - a1 - a2 ^ 2 / (4 * t)
    let p1 : ℝ := 7127406684 / 10000000000
    let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * quarticWindow v)
    let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * (quarticWindow v) ^ 2)
    M2 = (584322118 / 439962985 : ℝ) ∧
    M3 = (12050710340847 / 6114165602545 : ℝ) ∧
    (85492571 / 100000000 : ℝ) < a1 + a2 * M2 - t * M3 + c1 * p1 := by
  refine ⟨fun _ hs1 hs2 => quarticWindow_ge_lower hs1 hs2, quarticWindow_integral_eq_one, ?_⟩
  dsimp only
  refine ⟨quarticWindow_M2_exact, quarticWindow_M3_exact, ?_⟩
  rw [quarticWindow_M2_exact, quarticWindow_M3_exact]
  norm_num

/-! ## Part 3: Sharpness & Optimality (`n`-Cycle Parity Cliff & Strassen Zero Duality Gap) -/

private lemma arc_three_step_le {x₁ x₂ x₃ x₄ a : ℝ}
    (h1 : |x₁| ≤ a) (h2 : |x₂| ≤ a) (h3 : |x₃| ≤ a) (h4 : |x₄| ≤ a) :
    |x₁ - x₂| + |x₂ - x₃| + |x₃ - x₄| ≤ |x₁ - x₄| + 4 * a := by
  have hx1 := abs_le.mp h1
  have hx2 := abs_le.mp h2
  have hx3 := abs_le.mp h3
  have hx4 := abs_le.mp h4
  cases le_total x₁ x₂ with
  | inl h12 =>
    cases le_total x₂ x₃ with
    | inl h23 =>
      cases le_total x₃ x₄ with
      | inl h34 =>
        rw [abs_of_nonpos (sub_nonpos.mpr h12), abs_of_nonpos (sub_nonpos.mpr h23),
          abs_of_nonpos (sub_nonpos.mpr h34), abs_of_nonpos (by linarith)]
        linarith
      | inr h43 =>
        rw [abs_of_nonpos (sub_nonpos.mpr h12), abs_of_nonpos (sub_nonpos.mpr h23),
          abs_of_nonneg (sub_nonneg.mpr h43)]
        have := le_abs_self (x₁ - x₄)
        have := neg_le_abs (x₁ - x₄)
        linarith
    | inr h32 =>
      cases le_total x₃ x₄ with
      | inl h34 =>
        rw [abs_of_nonpos (sub_nonpos.mpr h12), abs_of_nonneg (sub_nonneg.mpr h32),
          abs_of_nonpos (sub_nonpos.mpr h34)]
        have := le_abs_self (x₁ - x₄)
        have := neg_le_abs (x₁ - x₄)
        linarith
      | inr h43 =>
        rw [abs_of_nonpos (sub_nonpos.mpr h12), abs_of_nonneg (sub_nonneg.mpr h32),
          abs_of_nonneg (sub_nonneg.mpr h43)]
        have := le_abs_self (x₁ - x₄)
        have := neg_le_abs (x₁ - x₄)
        linarith
  | inr h21 =>
    cases le_total x₂ x₃ with
    | inl h23 =>
      cases le_total x₃ x₄ with
      | inl h34 =>
        rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonpos (sub_nonpos.mpr h23),
          abs_of_nonpos (sub_nonpos.mpr h34)]
        have := le_abs_self (x₁ - x₄)
        have := neg_le_abs (x₁ - x₄)
        linarith
      | inr h43 =>
        rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonpos (sub_nonpos.mpr h23),
          abs_of_nonneg (sub_nonneg.mpr h43)]
        have := le_abs_self (x₁ - x₄)
        have := neg_le_abs (x₁ - x₄)
        linarith
    | inr h32 =>
      cases le_total x₃ x₄ with
      | inl h34 =>
        rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonneg (sub_nonneg.mpr h32),
          abs_of_nonpos (sub_nonpos.mpr h34)]
        have := le_abs_self (x₁ - x₄)
        have := neg_le_abs (x₁ - x₄)
        linarith
      | inr h43 =>
        rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonneg (sub_nonneg.mpr h32),
          abs_of_nonneg (sub_nonneg.mpr h43), abs_of_nonneg (by linarith)]
        linarith

private lemma cycleL1Aux_le_even (a : ℝ) (x₀ : ℝ) (hx₀ : |x₀| ≤ a) :
    ∀ xs : List ℝ, (∀ x ∈ xs, |x| ≤ a) →
      cycleL1Aux x₀ xs ≤ 2 * (xs.length : ℝ) * a := by
  intro xs hxs
  induction xs with
  | nil => simp [cycleL1Aux]
  | cons x tl ih =>
    cases tl with
    | nil =>
      simp only [cycleL1Aux, List.length_singleton, Nat.cast_one]
      have hx := hxs x (by simp)
      have := abs_le.mp hx
      have := abs_le.mp hx₀
      have hsub : |x - x₀| ≤ 2 * a := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    | cons y rest =>
      have hx := hxs x (by simp)
      have hy := hxs y (by simp)
      have htl : ∀ z ∈ y :: rest, |z| ≤ a := fun z hz => hxs z (by simp [hz])
      have hih := ih htl
      have h1 := abs_le.mp hx
      have h2 := abs_le.mp hy
      have hstep : |x - y| ≤ 2 * a := abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [cycleL1Aux, List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢
      linarith

private lemma cycleL1Aux_le_odd (a : ℝ) (x₀ : ℝ) (hx₀ : |x₀| ≤ a) :
    ∀ k : ℕ, ∀ x₁ : ℝ, ∀ rest : List ℝ, rest.length = 2 * k →
      (∀ x ∈ x₁ :: rest, |x| ≤ a) →
      cycleL1Aux x₀ (x₁ :: rest) ≤ |x₁ - x₀| + 4 * (k : ℝ) * a := by
  intro k
  induction k with
  | zero =>
    intro x₁ rest hlen _
    cases rest with
    | nil => simp [cycleL1Aux]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro x₁ rest hlen hxs
    rcases rest with _ | ⟨x₂, _ | ⟨x₃, tl⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hx1 := hxs x₁ (by simp)
      have hx2 := hxs x₂ (by simp)
      have hx3 := hxs x₃ (by simp)
      have hrest : ∀ z ∈ x₃ :: tl, |z| ≤ a := fun z hz => hxs z (by simp [hz])
      have hlen' : tl.length = 2 * k := by
        simp only [List.length_cons] at hlen
        omega
      have hih := ih x₃ tl hlen' hrest
      have harc : |x₁ - x₂| + |x₂ - x₃| + |x₃ - x₀| ≤ |x₁ - x₀| + 4 * a :=
        arc_three_step_le hx1 hx2 hx3 hx₀
      simp only [cycleL1Aux]
      push_cast
      linarith

/-- **Table A (Theorem 1.2(i) Exact `n`-Cycle Parity-Cliff Upper Bound):**
For every list `xs` of length `n` with entries in `[-a, a]`, `cycleL1 xs ≤ 4 * ⌊n/2⌋ * a`.
Inside Rudnick–Sarnak's `∑ |ξ_j| < 2` support zone this forces `a ≤ 1 / (2 ⌊n/2⌋)`. -/
theorem cycle_l1_parity_cliff_upper {a : ℝ} (xs : List ℝ)
    (hxs : ∀ x ∈ xs, |x| ≤ a) :
    cycleL1 xs ≤ 4 * ((xs.length / 2 : ℕ) : ℝ) * a := by
  cases xs with
  | nil => simp [cycleL1]
  | cons x₀ rest =>
    have hx₀ := hxs x₀ (by simp)
    rcases Nat.even_or_odd (x₀ :: rest).length with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hhalf : (x₀ :: rest).length / 2 = k := by omega
      have hlen : ((x₀ :: rest).length : ℝ) = 2 * (k : ℝ) := by
        have : (x₀ :: rest).length = 2 * k := by omega
        exact_mod_cast this
      rw [hhalf]
      have hev := cycleL1Aux_le_even a x₀ hx₀ (x₀ :: rest) hxs
      rw [hlen] at hev
      simp only [cycleL1]
      linarith
    · have hhalf : (x₀ :: rest).length / 2 = k := by omega
      have hrest_len : rest.length = 2 * k := by
        simp only [List.length_cons] at hk
        omega
      rw [hhalf]
      have hodd := cycleL1Aux_le_odd a x₀ hx₀ k x₀ rest hrest_len hxs
      simp only [cycleL1, sub_self, abs_zero, zero_add] at hodd ⊢
      exact hodd

/-! ## Part 4: Zero-Mollifier `m ≥ k` Multiplicity-Tail Master Theorem & Quartic Certificates -/

/-- Internal step: pointwise polynomial majorization `Φ_{x₀}(x) ≤ x₀² x - 2 x₀ x² + x³` on `[0, ∞)`. -/
private lemma quadraticTangentMinorant_le_poly {x₀ x : ℝ} (hx : 0 ≤ x) :
    quadraticTangentMinorant x₀ x ≤ x₀ ^ 2 * x - 2 * x₀ * x ^ 2 + x ^ 3 := by
  unfold quadraticTangentMinorant
  split_ifs
  · have : x₀ ^ 2 * x - 2 * x₀ * x ^ 2 + x ^ 3 = x * (x - x₀) ^ 2 := by ring
    rw [this]; positivity
  · linarith [show x * (x - x₀) ^ 2 = x₀ ^ 2 * x - 2 * x₀ * x ^ 2 + x ^ 3 by ring]

/-- Internal step: convexity of `Φ_{x₀}` on `[0, ∞)` for `x₀ ≥ 0`. -/
private lemma quadraticTangentMinorant_convex {x₀ x y θ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    quadraticTangentMinorant x₀ (θ * x + (1 - θ) * y) ≤
      θ * quadraticTangentMinorant x₀ x + (1 - θ) * quadraticTangentMinorant x₀ y := by
  set z : ℝ := θ * x + (1 - θ) * y
  unfold quadraticTangentMinorant
  by_cases hz : z ≤ x₀
  · rw [ite_eq_left hz]
    have h1 : 0 ≤ if x ≤ x₀ then (0 : ℝ) else x * (x - x₀) ^ 2 := by
      split_ifs <;> positivity
    have h2 : 0 ≤ if y ≤ x₀ then (0 : ℝ) else y * (y - x₀) ^ 2 := by
      split_ifs <;> positivity
    nlinarith
  · rw [ite_eq_right hz]
    push Not at hz
    have htan : ∀ u : ℝ, 0 ≤ u →
        z * (z - x₀) ^ 2 + (z - x₀) * (3 * z - x₀) * (u - z) ≤
          if u ≤ x₀ then 0 else u * (u - x₀) ^ 2 := by
      intro u hu
      split_ifs with hu0
      · have h1 : (z - x₀) * (z * (z - x₀) + (3 * z - x₀) * (u - z)) =
            z * (z - x₀) ^ 2 + (z - x₀) * (3 * z - x₀) * (u - z) := by ring
        rw [← h1]
        have hfac : z * (z - x₀) + (3 * z - x₀) * (u - z) ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
      · have hdiff :
            u * (u - x₀) ^ 2 - (z * (z - x₀) ^ 2 + (z - x₀) * (3 * z - x₀) * (u - z)) =
              (u - z) ^ 2 * (u + 2 * z - 2 * x₀) := by ring
        have hpos : 0 ≤ (u - z) ^ 2 * (u + 2 * z - 2 * x₀) := by
          have : 0 ≤ u + 2 * z - 2 * x₀ := by linarith
          exact mul_nonneg (sq_nonneg _) this
        linarith
    have htx := htan x hx
    have hty := htan y hy
    have hcomb : θ * (x - z) + (1 - θ) * (y - z) = 0 := by dsimp [z]; ring
    nlinarith

/-- Internal step: doubly-stochastic Jensen / Karamata trace inequality for `Φ_{x₀}`. -/
private lemma schur_horn_quadraticTangentMinorant_bound {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (P : ι → κ → ℝ) (m_val : ι → ℝ) (lam : κ → ℝ) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀)
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, m_val i = ∑ j ∈ u, P i j * lam j) :
    ∑ i ∈ s, quadraticTangentMinorant x₀ (m_val i) ≤
      x₀ ^ 2 * (∑ j ∈ u, lam j) - 2 * x₀ * (∑ j ∈ u, lam j ^ 2) + (∑ j ∈ u, lam j ^ 3) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (quadraticTangentMinorant x₀) := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hbe : b = 1 - a := by linarith
    subst hbe
    have ha1 : a ≤ 1 := by linarith
    simpa [smul_eq_mul] using quadraticTangentMinorant_convex hx₀ hx hy ha ha1
  have hrow_le : ∀ i ∈ s,
      quadraticTangentMinorant x₀ (m_val i) ≤
        ∑ j ∈ u, P i j * quadraticTangentMinorant x₀ (lam j) := by
    intro i hi
    rw [hdiag i hi]
    simpa [smul_eq_mul] using
      hconv.map_sum_le (t := u) (w := P i) (p := lam)
        (fun j hj => hP_nn i hi j hj) (hP_row i hi) (fun j hj => hlam j hj)
  have hsum1 :
      ∑ i ∈ s, quadraticTangentMinorant x₀ (m_val i) ≤
        ∑ i ∈ s, ∑ j ∈ u, P i j * quadraticTangentMinorant x₀ (lam j) :=
    Finset.sum_le_sum hrow_le
  have hswap :
      ∑ i ∈ s, ∑ j ∈ u, P i j * quadraticTangentMinorant x₀ (lam j) =
        ∑ j ∈ u, quadraticTangentMinorant x₀ (lam j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, hP_col j hj, one_mul]
  have hpoly :
      ∑ j ∈ u, quadraticTangentMinorant x₀ (lam j) ≤
        ∑ j ∈ u, (x₀ ^ 2 * lam j - 2 * x₀ * lam j ^ 2 + lam j ^ 3) :=
    Finset.sum_le_sum fun j hj => quadraticTangentMinorant_le_poly (hlam j hj)
  have hsplit :
      ∑ j ∈ u, (x₀ ^ 2 * lam j - 2 * x₀ * lam j ^ 2 + lam j ^ 3) =
        x₀ ^ 2 * (∑ j ∈ u, lam j) - 2 * x₀ * (∑ j ∈ u, lam j ^ 2) + (∑ j ∈ u, lam j ^ 3) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Internal module helper: doubly-stochastic `m ≥ k` multiplicity-tail bound feeding
`hermitian_psd_multiplicity_tail_bound` in `DistinctZeros/HermitianSpectral.lean`. -/
lemma schur_horn_multiplicity_tail_from_doubly_stochastic {ι κ : Type*} (s : Finset ι)
    (u : Finset κ) (P : ι → κ → ℝ) (m : ι → ℕ) (lam : κ → ℝ) (x₀ : ℝ) (k : ℕ)
    (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ < (k : ℝ))
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, (m i : ℝ) = ∑ j ∈ u, P i j * lam j) :
    ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ s.filter (fun i => k ≤ m i), (m i : ℝ)) ≤
      x₀ ^ 2 * (∑ i ∈ s, (m i : ℝ)) - 2 * x₀ * (∑ j ∈ u, (lam j) ^ 2) +
        (∑ j ∈ u, (lam j) ^ 3) := by
  have hx₀_nn : 0 ≤ x₀ := by linarith
  have hN : (∑ i ∈ s, (m i : ℝ)) = ∑ j ∈ u, lam j := by
    calc
      ∑ i ∈ s, (m i : ℝ) = ∑ i ∈ s, ∑ j ∈ u, P i j * lam j :=
        Finset.sum_congr rfl fun i hi => hdiag i hi
      _ = ∑ j ∈ u, ∑ i ∈ s, P i j * lam j := Finset.sum_comm
      _ = ∑ j ∈ u, lam j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_mul, hP_col j hj, one_mul]
  have h1 :
      ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ s.filter (fun i => k ≤ m i), (m i : ℝ)) ≤
        ∑ i ∈ s, quadraticTangentMinorant x₀ (m i : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ s.filter (fun i => k ≤ m i), ((k : ℝ) - x₀) ^ 2 * (m i : ℝ)
          ≤ ∑ i ∈ s.filter (fun i => k ≤ m i), quadraticTangentMinorant x₀ (m i : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hkm : (k : ℝ) ≤ (m i : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
        have hgt : ¬ ((m i : ℝ) ≤ x₀) := by linarith
        unfold quadraticTangentMinorant
        rw [ite_eq_right hgt]
        have hsq : ((k : ℝ) - x₀) ^ 2 ≤ ((m i : ℝ) - x₀) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (m i)]
      _ ≤ ∑ i ∈ s, quadraticTangentMinorant x₀ (m i : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        unfold quadraticTangentMinorant
        split_ifs
        · exact le_rfl
        · positivity
  have hSH := schur_horn_quadraticTangentMinorant_bound s u P (fun i => (m i : ℝ)) lam
    hx₀_nn hP_nn hP_row hP_col hlam hdiag
  rw [← hN] at hSH
  linarith

/-- **Table A (Theorem 1.3 Exact `intervalIntegral` Zero-Mollifier Multiplicity-Tail Certificates):**
Evaluates the multiplicity-tail bound on the exact kernel-certified `intervalIntegral` moments
`M₂(ψ)` and `M₃(ψ)` of `quarticWindow`, proving simultaneously with zero mollifiers:
1. Pure `n = 3` simple zeros (`k = 2, x₀ = 51/50`): `1 - h₂ > 0.685556`;
2. `m ≥ 3` zeros (`k = 3, x₀ = 301/250`): `h₃ < 0.068967` and `h₃ / 3 < 0.022989`;
3. `m ≥ 4` zeros (`k = 4, x₀ = 1251/1000`): `h₄ < 0.028187` and `h₄ / 4 < 0.007047`. -/
theorem quarticWindow_multiplicity_tail_certificates :
    let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * quarticWindow v)
    let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * (quarticWindow v) ^ 2)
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
    h4 / 4 < (7047 / 1000000 : ℝ) := by
  dsimp only
  rw [quarticWindow_M2_exact, quarticWindow_M3_exact]
  norm_num

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness 1: Non-vacuity of `schur_horn_distinct_zeros_from_doubly_stochastic` on `Fin 3`. -/
example :
    let t : ℝ := 1031 / 18000
    let a1 : ℝ := 5 / 6 - 6 * t
    let a2 : ℝ := 5 * t - 1 / 6
    let c1 : ℝ := 1 - a1 - a2 ^ 2 / (4 * t)
    let m : Fin 3 → ℕ := fun i => i.1 + 1
    let lam : Fin 3 → ℝ := ![1 / 2, 5 / 2, 3]
    a1 * (∑ i ∈ (Finset.univ : Finset (Fin 3)), (m i : ℝ)) +
        a2 * (∑ j ∈ (Finset.univ : Finset (Fin 3)), lam j ^ 2) -
        t * (∑ j ∈ (Finset.univ : Finset (Fin 3)), lam j ^ 3) +
        c1 * (∑ i ∈ (Finset.univ : Finset (Fin 3)),
          if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) := by
  dsimp only
  let P : Fin 3 → Fin 3 → ℝ :=
    ![![3 / 4, 1 / 4, 0],
      ![1 / 4, 3 / 4, 0],
      ![0, 0, 1]]
  refine schur_horn_distinct_zeros_from_doubly_stochastic
    (s := (Finset.univ : Finset (Fin 3))) (u := (Finset.univ : Finset (Fin 3)))
    P (fun i => i.1 + 1) ![1 / 2, 5 / 2, 3] (t := 1031 / 18000)
    (by intro i _; omega) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i _ j _
    fin_cases i <;> fin_cases j <;> simp [P] <;> norm_num
  · intro i _
    fin_cases i <;> simp [P, Fin.sum_univ_three] <;> norm_num
  · intro j _
    fin_cases j <;> simp [P, Fin.sum_univ_three] <;> norm_num
  · intro j _
    fin_cases j
    · simp
    · simp; norm_num
    · simp
  · intro i _
    fin_cases i <;> simp [P, Fin.sum_univ_three] <;> norm_num

/-- Witness 2: Non-vacuity of Part 2 (`quarticWindow` certificate, Gini symmetry, and
multiplicity-tail certificates). -/
example :
    ((843 / 1069 : ℝ) ≤ quarticWindow (1 / 2)) ∧
    (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), quarticWindow s = 1) ∧
    (4 * (∫ r in (0 : ℝ)..1, (1 - r) ^ 3) + 6 * (∫ r in (0 : ℝ)..1, (1 - r) * (1 - (1 - r))) = 2) ∧
    (let t : ℝ := 1031 / 18000
     let a1 : ℝ := 5 / 6 - 6 * t
     let a2 : ℝ := 5 * t - 1 / 6
     let c1 : ℝ := 1 - a1 - a2 ^ 2 / (4 * t)
     let p1 : ℝ := 7127406684 / 10000000000
     let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
       (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
         ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * quarticWindow v)
     let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
       3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
         ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * (quarticWindow v) ^ 2)
     (85492571 / 100000000 : ℝ) < a1 + a2 * M2 - t * M3 + c1 * p1) ∧
    (let M2 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
       (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
         ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * quarticWindow v)
     let M3 : ℝ := (∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
       3 * (∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
         ∫ v in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), |u - v| * quarticWindow u * (quarticWindow v) ^ 2)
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
     h4 / 4 < (7047 / 1000000 : ℝ)) :=
  ⟨quarticWindow_distinct_zeros_certificate.1 (1 / 2) (by norm_num) le_rfl,
    quarticWindow_distinct_zeros_certificate.2.1,
    gini_cubic_symmetry_identity (fun r => 1 - r) (by fun_prop) (fun r => by ring),
    quarticWindow_distinct_zeros_certificate.2.2.2.2,
    quarticWindow_multiplicity_tail_certificates⟩

/-- Witness 3: Non-vacuity of `cycle_l1_parity_cliff_upper` at `n = 4`. -/
example : cycleL1 [-(1 / 4 : ℝ), 1 / 4, -(1 / 4), 1 / 4] ≤ 4 * ((4 / 2 : ℕ) : ℝ) * (1 / 4) := by
  refine cycle_l1_parity_cliff_upper [-(1 / 4 : ℝ), 1 / 4, -(1 / 4), 1 / 4] ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

/-- Witness 4: Non-vacuity of `schur_horn_multiplicity_tail_from_doubly_stochastic` on `Fin 3` (`k = 3`). -/
example :
    let m : Fin 3 → ℕ := fun i => i.1 + 1
    let lam : Fin 3 → ℝ := ![1 / 2, 5 / 2, 3]
    ((3 : ℝ) - 6 / 5) ^ 2 *
        (∑ i ∈ (Finset.univ : Finset (Fin 3)).filter (fun i => 3 ≤ m i), (m i : ℝ)) ≤
      (6 / 5 : ℝ) ^ 2 * (∑ i ∈ (Finset.univ : Finset (Fin 3)), (m i : ℝ)) -
        2 * (6 / 5) * (∑ j ∈ (Finset.univ : Finset (Fin 3)), (lam j) ^ 2) +
        (∑ j ∈ (Finset.univ : Finset (Fin 3)), (lam j) ^ 3) := by
  dsimp only
  let P : Fin 3 → Fin 3 → ℝ :=
    ![![3 / 4, 1 / 4, 0],
      ![1 / 4, 3 / 4, 0],
      ![0, 0, 1]]
  refine schur_horn_multiplicity_tail_from_doubly_stochastic
    (s := (Finset.univ : Finset (Fin 3))) (u := (Finset.univ : Finset (Fin 3)))
    P (fun i => i.1 + 1) ![1 / 2, 5 / 2, 3] (6 / 5) 3
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro i _ j _
    fin_cases i <;> fin_cases j <;> simp [P] <;> norm_num
  · intro i _
    fin_cases i <;> simp [P, Fin.sum_univ_three] <;> norm_num
  · intro j _
    fin_cases j <;> simp [P, Fin.sum_univ_three] <;> norm_num
  · intro j _
    fin_cases j
    · simp
    · simp; norm_num
    · simp
  · intro i _
    fin_cases i <;> simp [P, Fin.sum_univ_three] <;> norm_num

end DistinctZeros
