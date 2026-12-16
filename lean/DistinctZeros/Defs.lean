/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for Extended Cubic Schur–Horn Zero-Multiplicity Bounds

Pure mathematical definitions with zero proofs, shared by `Statement.lean`
(comparator theorem specification), `Headline.lean` (inline-typed showcase),
and the zero-`sorry` proof modules under `DistinctZeros/`.
-/

namespace DistinctZeros

/-- Piecewise `C¹` convex minorant `φ_t(x)` of `g_t(x) = -(5t - 1/6) x² + t x³` on `[0, ∞)`
with `φ_t(0) = 0` and tangent point `x₀ = (5t - 1/6) / (2t) ∈ [1, 2]` for `t ∈ [1/18, 1/6]`. -/
noncomputable def cubicMinorant (t x : ℝ) : ℝ :=
  if x ≤ (5 * t - 1 / 6) / (2 * t) then
    -((5 * t - 1 / 6) ^ 2 / (4 * t)) * x
  else
    -(5 * t - 1 / 6) * x ^ 2 + t * x ^ 3

/-- Exact rational even quartic probability density on `[-1/2, 1/2]`:
`ψ(s) = (12 / 1069) * (100 - 149 s² + 120 s⁴)`. -/
noncomputable def quarticWindow (s : ℝ) : ℝ :=
  (12 / 1069 : ℝ) * (100 - 149 * s ^ 2 + 120 * s ^ 4)

/-- Recursive closed-cycle `ℓ¹` sum for a nonempty list `x :: xs` closing back to `x₀`. -/
def cycleL1Aux (x₀ : ℝ) : List ℝ → ℝ
  | [] => 0
  | [x] => |x - x₀|
  | x :: y :: rest => |x - y| + cycleL1Aux x₀ (y :: rest)

/-- Exact closed `n`-cycle `ℓ¹` perimeter `∑ |s_j - s_{j+1}|` of a list `xs`. -/
def cycleL1 : List ℝ → ℝ
  | [] => 0
  | x₀ :: rest => cycleL1Aux x₀ (x₀ :: rest)

/-- The `C¹` convex quadratic-tangent minorant `Φ_{x₀}(x) = x * (max 0 (x - x₀))²` on `[0, ∞)`. -/
noncomputable def quadraticTangentMinorant (x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then 0 else x * (x - x₀) ^ 2

end DistinctZeros
