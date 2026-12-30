module

public import MaskMinimum
public import Eight

/-!
# Exact minimum, classification and the first order of eventual uniqueness

The statement below uses the four unmodified mask definitions from
Formal Conjectures. The proof of the minimum does not require uniqueness.
-/

@[expose] public section
namespace OeisA402716

/-- Po-Han Shih's theorem transferred to the enumeration by masks. -/
theorem clique_with_leaves (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  exact MaskBridge.solved n hn

/-- The enumeration in Formal Conjectures has an explicit square-root optimizer. -/
theorem exact_value (n : ℕ) (hn : 1 ≤ n) : a n = CliqueMinimum.cost n n.sqrt :=
  MaskBridge.a_eq hn (CliqueMinimum.graph_minimum n hn)

end OeisA402716

namespace CliqueMinimum

/-- Nine is the first order from which all minimizing graphs are unique
up to isomorphism. This does not assert failure at every smaller order. -/
theorem sharp_threshold :
    IsLeast {N : ℕ | ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), Extremal G ∧
      ∀ H : SimpleGraph (Fin n), Extremal H → Nonempty (G ≃g H)} 9 := by
  refine ⟨fun _ hn => unique_extremizer hn, ?_⟩
  intro N h
  by_contra! hlt
  obtain ⟨G, _, hG⟩ := h 8 (by omega)
  obtain ⟨H, K, hH, hK, hne⟩ := eight
  obtain ⟨i⟩ := hG H hH
  obtain ⟨j⟩ := hG K hK
  exact hne.false (i.symm.trans j)

end CliqueMinimum
