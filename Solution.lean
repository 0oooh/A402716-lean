module

public import Complete

/-!
# Proofs of the A402716 statements

`Complete` exports the proofs of `OeisA402716.clique_with_leaves` and
`OeisA402716.exact_value` as well as `CliqueMinimum.classify`,
`CliqueMinimum.eight` and `CliqueMinimum.sharp_threshold`. The theorem below
identifies the output of the mask algorithm with the minimum over graphs.
-/

public section

namespace OeisA402716

/-- The mask minimum is attained and least for the direct edge expansion. -/
theorem graph_minimum (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {w : ℕ | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ GraphBound.OEIS.monomials G = w} (a n) := by
  rw [exact_value n hn]
  exact CliqueMinimum.graph_minimum n hn

end OeisA402716
