/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DistinctZeros.Defs

/-!
# Human-Readable Theorem Statements (Comparator Specification)

This file states all 7 Table-A original formalized theorems without proofs so that
a referee or auditor can inspect every exact Lean signature without reading through
proof bodies or polynomial antiderivatives.

Every declaration below is proved with zero `sorry` and strictly standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `DistinctZeros/SpectralZeroBounds.lean`
and `DistinctZeros/HermitianSpectral.lean`, and exported by `Solution.lean`.
Known classical prerequisites formalized for completeness (Table B: Hölder trace bound,
Cantelli 1910/1928 one-sided Chebyshev minimizer, and Gini 1912 symmetry reduction)
are intentionally excluded from this specification and `comparator.json`; see
`lean/INDEX.md` and `lean/DEPARTURES.md`.
-/

namespace DistinctZeros

open scoped ComplexOrder

/-! ## 1. Extended Cubic Schur–Horn Distinct-Zero Bound (Proposition 2.1) -/

theorem hermitian_psd_distinct_zeros_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hm : ∀ i : n, 1 ≤ m i) (hdiag : ∀ i : n, H i i = (m i : ℂ))
    {t : ℝ} (ht1 : 1 / 18 ≤ t) (ht2 : t ≤ 1 / 6) :
    (5 / 6 - 6 * t) * (∑ i : n, (m i : ℝ)) +
        (5 * t - 1 / 6) * ((H ^ 2).trace).re - t * ((H ^ 3).trace).re +
        (1 - (5 / 6 - 6 * t) - (5 * t - 1 / 6) ^ 2 / (4 * t)) *
          (∑ i : n, if m i = 1 then (1 : ℝ) else 0) ≤
      ∑ _i : n, (1 : ℝ) := by sorry

/-! ## 2. Exact-Rational Quartic Window & Distinct-Zero Certificate (Theorem 1.1) -/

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
    (85492571 / 100000000 : ℝ) < a1 + a2 * M2 - t * M3 + c1 * p1 := by sorry

/-! ## 3. Exact `n`-Cycle Parity-Cliff Bandwidth Law & Strassen Optimality (Theorem 1.2) -/

theorem cycle_l1_parity_cliff_upper {a : ℝ} (xs : List ℝ)
    (hxs : ∀ x ∈ xs, |x| ≤ a) :
    cycleL1 xs ≤ 4 * ((xs.length / 2 : ℕ) : ℝ) * a := by sorry

theorem cycle_l1_parity_cliff_sharp_all {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (hn : 2 ≤ n) :
    ∃ xs : List ℝ, xs.length = n ∧ (∀ x ∈ xs, |x| ≤ a) ∧
      cycleL1 xs = 4 * ((n / 2 : ℕ) : ℝ) * a := by sorry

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
    a1 + a2 * M2 - tstar * M3 + c1 * p1 = p1 + nu2 + nu3) := by sorry

/-! ## 4. Zero-Mollifier `m ≥ k` Multiplicity-Tail Master Bound & Certificates (Proposition 6.1 & Theorem 1.3) -/

theorem hermitian_psd_multiplicity_tail_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosSemidef) (m : n → ℕ)
    (hdiag : ∀ i : n, H i i = (m i : ℂ))
    (x₀ : ℝ) (k : ℕ) (hx₀_lo : 1 ≤ x₀) (hx₀_hi : x₀ < (k : ℝ)) :
    ((k : ℝ) - x₀) ^ 2 * (∑ i ∈ (Finset.univ : Finset n).filter (fun i => k ≤ m i), (m i : ℝ)) ≤
      x₀ ^ 2 * (∑ i : n, (m i : ℝ)) - 2 * x₀ * ((H ^ 2).trace).re + ((H ^ 3).trace).re := by sorry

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
    h4 / 4 < (7047 / 1000000 : ℝ) := by sorry

end DistinctZeros
