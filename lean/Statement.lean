import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DistinctZeros.Defs

/-!
# Human-Readable Theorem Statements (Comparator Specification)

This file states all 26 formalized theorems without proofs so that a referee or
auditor can inspect every exact Lean signature without reading through proof
bodies or polynomial antiderivatives.

Every declaration below is proved with zero `sorry` and strictly standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `DistinctZeros/SpectralZeroBounds.lean`
and `DistinctZeros/HermitianSpectral.lean`, and exported by `Solution.lean`.
See `comparator.json` and `lean/README.md`.
-/

namespace DistinctZeros

open scoped ComplexOrder

/-! ## Part 1: Extended Cubic Schur–Horn Distinct-Zero Inequality -/

theorem cubicMinorant_le_poly {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    cubicMinorant t x ≤ -(5 * t - 1 / 6) * x ^ 2 + t * x ^ 3 := by sorry

theorem cubicMinorant_convex {t x y θ : ℝ}
    (ht1 : 1 / 18 ≤ t) (_ht2 : t ≤ 1 / 6)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    cubicMinorant t (θ * x + (1 - θ) * y) ≤
      θ * cubicMinorant t x + (1 - θ) * cubicMinorant t y := by sorry

theorem extended_cubic_integer_bound {t : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (m : ℕ) (hm : 1 ≤ m) :
    (5 / 6 - 6 * t) * (m : ℝ) - cubicMinorant t (m : ℝ) +
        (if m = 1 then 1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t) else 0) ≤ 1 := by sorry

theorem extended_cubic_schur_horn_distinct_zeros {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 1 ≤ m i) {t M2 M3 : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (hschur : ∑ i ∈ s, cubicMinorant t (m i : ℝ) ≤ -(5 * t - 1 / 6) * M2 + t * M3) :
    (5 / 6 - 6 * t) * (∑ i ∈ s, (m i : ℝ)) + (5 * t - 1 / 6) * M2 - t * M3 +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i ∈ s, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i ∈ s, (1 : ℝ) := by sorry

theorem schur_horn_cubicMinorant_bound {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (P : ι → κ → ℝ) (m_val : ι → ℝ) (lam : κ → ℝ) {t : ℝ}
    (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6)
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, m_val i = ∑ j ∈ u, P i j * lam j) :
    ∑ i ∈ s, cubicMinorant t (m_val i) ≤
      -(5 * t - 1 / 6) * (∑ j ∈ u, lam j ^ 2) + t * (∑ j ∈ u, lam j ^ 3) := by sorry

theorem schur_horn_distinct_zeros_from_doubly_stochastic {ι κ : Type*} (s : Finset ι) (u : Finset κ)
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
      ∑ _i ∈ s, (1 : ℝ) := by sorry

/-! ## Part 2: Exact-Rational Quartic Window & Direct `intervalIntegral` Moments -/

theorem quarticWindow_ge_lower {s : ℝ} (hs1 : -(1 / 2 : ℝ) ≤ s) (hs2 : s ≤ 1 / 2) :
    (843 / 1069 : ℝ) ≤ quarticWindow s := by sorry

theorem quarticWindow_integral_eq_one :
    ∫ s in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), quarticWindow s = 1 := by sorry

theorem gini_cubic_symmetry_identity (F : ℝ → ℝ) (hF_cont : Continuous F)
    (hF_sym : ∀ r : ℝ, F (1 - r) = 1 - F r) :
    4 * (∫ r in (0 : ℝ)..1, F r ^ 3) + 6 * (∫ r in (0 : ℝ)..1, F r * (1 - F r)) = 2 := by sorry

theorem quarticWindow_M2_exact :
    (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, quarticWindow v) +
          ∫ v in u..(1 / 2 : ℝ), v * quarticWindow v)) =
      (584322118 / 439962985 : ℝ) := by sorry

theorem quarticWindow_M3_exact :
    (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, (quarticWindow v) ^ 2) +
          ∫ v in u..(1 / 2 : ℝ), v * (quarticWindow v) ^ 2)) =
      (12050710340847 / 6114165602545 : ℝ) := by sorry

theorem quarticWindow_distinct_zeros_certificate :
    let t : ℝ := 1031 / 18000
    let a1 : ℝ := 5 / 6 - 6 * t
    let a2 : ℝ := 5 * t - 1 / 6
    let c1 : ℝ := 1 - a1 - a2 ^ 2 / (4 * t)
    let p1 : ℝ := 7127406684 / 10000000000
    let M2 : ℝ := (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, quarticWindow v) +
          ∫ v in u..(1 / 2 : ℝ), v * quarticWindow v))
    let M3 : ℝ := (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, (quarticWindow v) ^ 2) +
          ∫ v in u..(1 / 2 : ℝ), v * (quarticWindow v) ^ 2))
    (85492571 / 100000000 : ℝ) < a1 + a2 * M2 - t * M3 + c1 * p1 := by sorry

/-! ## Part 3: Sharpness & Optimality (`n`-Cycle Parity Cliff & Strassen Zero Duality Gap) -/

theorem cycle_l1_parity_cliff_upper {a : ℝ} (xs : List ℝ)
    (hxs : ∀ x ∈ xs, |x| ≤ a) :
    cycleL1 xs ≤ 4 * ((xs.length / 2 : ℕ) : ℝ) * a := by sorry

theorem cycle_l1_parity_cliff_sharp {a : ℝ} (ha : 0 ≤ a) :
    cycleL1 [-a, a, -a] = 4 * a ∧ cycleL1 [-a, a, -a, a] = 8 * a := by sorry

theorem strassen_cubic_primal_optimality {t ν₁ ν₂ ν₃ : ℝ}
    (ht1 : 1 / 18 ≤ t) (_ht2 : t ≤ 1 / 6) :
    let a₁ : ℝ := 5 / 6 - 6 * t
    let a₂ : ℝ := 5 * t - 1 / 6
    let x₀ : ℝ := a₂ / (2 * t)
    let c₁ : ℝ := 1 - a₁ - a₂ ^ 2 / (4 * t)
    let N : ℝ := ν₁ + 2 * ν₂ + 3 * ν₃
    let M₂ : ℝ := (ν₁ / x₀) * x₀ ^ 2 + ν₂ * (2 : ℝ) ^ 2 + ν₃ * (3 : ℝ) ^ 2
    let M₃ : ℝ := (ν₁ / x₀) * x₀ ^ 3 + ν₂ * (2 : ℝ) ^ 3 + ν₃ * (3 : ℝ) ^ 3
    a₁ * N + a₂ * M₂ - t * M₃ + c₁ * ν₁ = ν₁ + ν₂ + ν₃ := by sorry

/-! ## Part 4: Zero-Mollifier `m ≥ k` Multiplicity-Tail Master Theorem & Quartic Certificates -/

theorem quadraticTangentMinorant_le_poly {x₀ x : ℝ} (hx : 0 ≤ x) :
    quadraticTangentMinorant x₀ x ≤ x₀ ^ 2 * x - 2 * x₀ * x ^ 2 + x ^ 3 := by sorry

theorem quadraticTangentMinorant_convex {x₀ x y θ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    quadraticTangentMinorant x₀ (θ * x + (1 - θ) * y) ≤
      θ * quadraticTangentMinorant x₀ x + (1 - θ) * quadraticTangentMinorant x₀ y := by sorry

theorem schur_horn_quadraticTangentMinorant_bound {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (P : ι → κ → ℝ) (m_val : ι → ℝ) (lam : κ → ℝ) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀)
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, m_val i = ∑ j ∈ u, P i j * lam j) :
    ∑ i ∈ s, quadraticTangentMinorant x₀ (m_val i) ≤
      x₀ ^ 2 * (∑ j ∈ u, lam j) - 2 * x₀ * (∑ j ∈ u, lam j ^ 2) + (∑ j ∈ u, lam j ^ 3) := by sorry

theorem schur_horn_multiplicity_tail_from_doubly_stochastic {ι κ : Type*} (s : Finset ι)
    (u : Finset κ) (P : ι → κ → ℝ) (m : ι → ℕ) (lam : κ → ℝ) (x₀ : ℝ) (k : ℕ)
    (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ < (k : ℝ))
    (hP_nn : ∀ i ∈ s, ∀ j ∈ u, 0 ≤ P i j)
    (hP_row : ∀ i ∈ s, ∑ j ∈ u, P i j = 1)
    (hP_col : ∀ j ∈ u, ∑ i ∈ s, P i j = 1)
    (hlam : ∀ j ∈ u, 0 ≤ lam j)
    (hdiag : ∀ i ∈ s, (m i : ℝ) = ∑ j ∈ u, P i j * lam j) :
    ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ s.filter (fun i => k ≤ m i), (m i : ℝ)) ≤
      x₀ ^ 2 * (∑ i ∈ s, (m i : ℝ)) - 2 * x₀ * (∑ j ∈ u, (lam j) ^ 2) +
        (∑ j ∈ u, (lam j) ^ 3) := by sorry

theorem strassen_tail_primal_optimality {x₀ ν₁ ν_k : ℝ} {k : ℕ}
    (hx₀ : 0 < x₀) :
    let N : ℝ := ν₁ + (k : ℝ) * ν_k
    let M₂ : ℝ := (ν₁ / x₀) * x₀ ^ 2 + ν_k * (k : ℝ) ^ 2
    let M₃ : ℝ := (ν₁ / x₀) * x₀ ^ 3 + ν_k * (k : ℝ) ^ 3
    ((k : ℝ) - x₀) ^ 2 * ((k : ℝ) * ν_k) = x₀ ^ 2 * N - 2 * x₀ * M₂ + M₃ := by sorry

theorem quarticWindow_multiplicity_tail_certificates :
    let M2 : ℝ := (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, quarticWindow v) +
          ∫ v in u..(1 / 2 : ℝ), v * quarticWindow v))
    let M3 : ℝ := (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, (quarticWindow v) ^ 2) +
          ∫ v in u..(1 / 2 : ℝ), v * (quarticWindow v) ^ 2))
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
    h4 / 4 < (7047 / 1000000 : ℝ) := by sorry

/-! ## Part 5: Complex Hermitian PSD Matrices, General-`n` Sharpness & Closed-Form Minimum -/

theorem hermitian_psd_distinct_zeros_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hm : ∀ i : n, 1 ≤ m i) (hdiag : ∀ i : n, H i i = (m i : ℂ))
    {t : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6) :
    (5 / 6 - 6 * t) * (∑ i : n, (m i : ℝ)) +
        (5 * t - 1 / 6) * ((H ^ 2).trace).re - t * ((H ^ 3).trace).re +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i : n, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i : n, (1 : ℝ) := by sorry

theorem hermitian_psd_multiplicity_tail_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hdiag : ∀ i : n, H i i = (m i : ℂ))
    (x₀ : ℝ) (k : ℕ) (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ < (k : ℝ)) :
    ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ (Finset.univ : Finset n).filter (fun i => k ≤ m i), (m i : ℝ)) ≤
      x₀ ^ 2 * (∑ i : n, (m i : ℝ)) - 2 * x₀ * ((H ^ 2).trace).re + ((H ^ 3).trace).re := by sorry

theorem hermitian_psd_trace4_holder_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) :
    (((H ^ 2).trace).re) ^ 3 ≤ ((H.trace).re) ^ 2 * ((H ^ 4).trace).re := by sorry

theorem cycle_l1_parity_cliff_sharp_all {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (hn : 2 ≤ n) :
    ∃ xs : List ℝ, xs.length = n ∧ (∀ x ∈ xs, |x| ≤ a) ∧
      cycleL1 xs = 4 * ((n / 2 : ℕ) : ℝ) * a := by sorry

theorem multiplicity_tail_closed_form_min {M2 M3 : ℝ} {k : ℕ}
    (_hM2_lo : 1 < M2) (hM2_hi : M2 < (k : ℝ))
    (hM3_lo : M2 ^ 2 ≤ M3) (hM3_hi : M3 ≤ ((k : ℝ) + 1) * M2 - (k : ℝ)) :
    let xstar : ℝ := ((k : ℝ) * M2 - M3) / ((k : ℝ) - M2)
    1 ≤ xstar ∧ xstar < (k : ℝ) ∧
    (xstar ^ 2 - 2 * xstar * M2 + M3) / ((k : ℝ) - xstar) ^ 2 =
      (M3 - M2 ^ 2) / ((k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3) ∧
    ∀ x₀ : ℝ, 1 ≤ x₀ → x₀ < (k : ℝ) →
      (M3 - M2 ^ 2) / ((k : ℝ) ^ 2 - 2 * (k : ℝ) * M2 + M3) ≤
        (x₀ ^ 2 - 2 * x₀ * M2 + M3) / ((k : ℝ) - x₀) ^ 2 := by sorry

theorem quarticWindow_strassen_primal_positive :
    let p1 : ℝ := 7127406684 / 10000000000
    let M2 : ℝ := (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 2) +
      (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, quarticWindow v) +
          ∫ v in u..(1 / 2 : ℝ), v * quarticWindow v))
    let M3 : ℝ := (2 * ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (quarticWindow s) ^ 3) +
      3 * (4 * ∫ u in (0 : ℝ)..(1 / 2 : ℝ), quarticWindow u *
        (u * (∫ v in (0 : ℝ)..u, (quarticWindow v) ^ 2) +
          ∫ v in u..(1 / 2 : ℝ), v * (quarticWindow v) ^ 2))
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
    a1 + a2 * M2 - tstar * M3 + c1 * p1 = p1 + nu2 + nu3 := by sorry

end DistinctZeros
