import Solution

/-!
# Axiom Audit Target

Prints the exact axiom dependencies of all 21 formalized theorems in `Solution`.
Checked automatically by `scripts/check_axioms.py` and GitHub Actions CI.
-/

#print axioms DistinctZeros.cubicMinorant_le_poly
#print axioms DistinctZeros.cubicMinorant_convex
#print axioms DistinctZeros.extended_cubic_integer_bound
#print axioms DistinctZeros.extended_cubic_schur_horn_distinct_zeros
#print axioms DistinctZeros.schur_horn_cubicMinorant_bound
#print axioms DistinctZeros.schur_horn_distinct_zeros_from_doubly_stochastic
#print axioms DistinctZeros.quarticWindow_ge_lower
#print axioms DistinctZeros.quarticWindow_integral_eq_one
#print axioms DistinctZeros.gini_cubic_symmetry_identity
#print axioms DistinctZeros.quarticWindow_M2_exact
#print axioms DistinctZeros.quarticWindow_M3_exact
#print axioms DistinctZeros.quarticWindow_distinct_zeros_certificate
#print axioms DistinctZeros.cycle_l1_parity_cliff_upper
#print axioms DistinctZeros.cycle_l1_parity_cliff_sharp
#print axioms DistinctZeros.strassen_cubic_primal_optimality
#print axioms DistinctZeros.quadraticTangentMinorant_le_poly
#print axioms DistinctZeros.quadraticTangentMinorant_convex
#print axioms DistinctZeros.schur_horn_quadraticTangentMinorant_bound
#print axioms DistinctZeros.schur_horn_multiplicity_tail_from_doubly_stochastic
#print axioms DistinctZeros.strassen_tail_primal_optimality
#print axioms DistinctZeros.quarticWindow_multiplicity_tail_certificates
