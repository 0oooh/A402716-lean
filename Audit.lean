module

import Solution

/-! Inspect graph definitions and the axioms of all main results. -/

open CliqueMinimum
#print Extremal
#print Shape
#check classify
#check unique_extremizer
#print axioms GraphBound.EdgePolynomial.reduced_product
#print axioms GraphBound.OEIS.A402716
#print axioms sqrt_optimal
#print axioms unique_size
#print axioms graph_minimum
#print axioms forced_exclusive
#print axioms forced_clique
#print axioms forced_private
#print axioms balanced_of_equality
#print axioms shape_iso
#print axioms classify
#print axioms unique_extremizer

example : cost 9 (Nat.sqrt 9) = 40 := by
  rw [← (Nat.eq_sqrt (a := 3) (n := 9)).mpr (by decide)]
  decide +kernel
example : cost 16 (Nat.sqrt 16) = 235 := by
  rw [← (Nat.eq_sqrt (a := 4) (n := 16)).mpr (by decide)]
  decide +kernel
example : cost 17 (Nat.sqrt 17) = 299 := by
  rw [← (Nat.eq_sqrt (a := 4) (n := 17)).mpr (by decide)]
  decide +kernel

#check CliqueMinimum.eight
#check OeisA402716.clique_with_leaves
#print axioms MaskBridge.Rep.diff
#print axioms MaskBridge.Rep.count
#print axioms MaskBridge.candidates
#print axioms OeisA402716.clique_with_leaves
#print axioms OeisA402716.exact_value
#print axioms CliqueMinimum.eight
#check CliqueMinimum.sharp_threshold
#print axioms CliqueMinimum.sharp_threshold
#print axioms OeisA402716.graph_minimum
