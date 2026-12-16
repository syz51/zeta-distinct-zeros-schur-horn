/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution
import Headline

/-!
# Axiom Audit Target

Prints the exact axiom dependencies of all 7 Table-A comparator-verified theorems in
`Solution`, the 6 inline-typed headline wrappers in `Headline`, and the 3 Table-B
classical prerequisites formalized for completeness.
Checked locally by `scripts/check_axioms.py` and in CI's strict build job.
-/

-- Table A — Comparator-verified original theorems (7 declarations)
#print axioms DistinctZeros.hermitian_psd_distinct_zeros_bound
#print axioms DistinctZeros.quarticWindow_distinct_zeros_certificate
#print axioms DistinctZeros.cycle_l1_parity_cliff_upper
#print axioms DistinctZeros.cycle_l1_parity_cliff_sharp_all
#print axioms DistinctZeros.quarticWindow_strassen_primal_positive
#print axioms DistinctZeros.hermitian_psd_multiplicity_tail_bound
#print axioms DistinctZeros.quarticWindow_multiplicity_tail_certificates

-- Inline-typed Headline showcase (6 wrappers covering all 7 Table-A theorems)
#print axioms DistinctZeros.Headline.headline_prop2_1_hermitian_psd_distinct_zeros
#print axioms DistinctZeros.Headline.headline_thm1_1_quartic_distinct_zeros_certificate
#print axioms DistinctZeros.Headline.headline_thm1_2i_cycle_l1_parity_cliff
#print axioms DistinctZeros.Headline.headline_thm1_2ii_strassen_optimality
#print axioms DistinctZeros.Headline.headline_prop6_1_hermitian_psd_multiplicity_tail
#print axioms DistinctZeros.Headline.headline_thm1_3_quartic_multiplicity_tails

-- Table B — Known / classical prerequisites formalized for completeness (3 declarations)
#print axioms DistinctZeros.hermitian_psd_trace4_holder_bound
#print axioms DistinctZeros.multiplicity_tail_closed_form_min
#print axioms DistinctZeros.gini_cubic_symmetry_identity
