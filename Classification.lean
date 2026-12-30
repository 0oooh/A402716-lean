module

public import GraphMinimum
public import Clique
public import Private
public import Exclusive
public import Isomorphism

/-!
# The equality case for A402716

Po-Han Shih's graph minimum theorem supplies existence and the matching
bounds. Here we classify *every* minimizer from order nine onwards.
-/

@[expose] public section
namespace CliqueMinimum
open GraphBound GraphBound.OEIS Finset
open scoped Classical

/-- A connected graph minimizes the reduced edge-indicator support among
all connected graphs of the same order. -/
def Extremal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ H : SimpleGraph (Fin n), H.Connected → monomials G ≤ monomials H

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

/-- All minimizing graphs of order at least nine consist of a clique on
⌊√n⌋ vertices and private leaves, with the leaf counts differing by at most one. -/
theorem classify (hn : 9 ≤ n) (hG : Extremal G) :
    ∃ A B, Shape G A B n.sqrt ((n - n.sqrt) / n.sqrt) := by
  have opt := graph_minimum n (by omega)
  obtain ⟨F, hF, hval⟩ := opt.1
  have ht : terms G univ = cost n n.sqrt := by
    rw [← monomials_eq]
    exact le_antisymm ((hG.2 F hF).trans_eq hval) (opt.2 ⟨G, hG.1, rfl⟩)
  have hj := (joined_univ G).mpr hG.1
  have hr := sqrt_leastAt n (by omega)
  have htwo : cost n n.sqrt < cost n 2 :=
    lt_of_le_of_lt (sqrt_optimal n (by omega) 3 (by decide) (by omega))
      (below_sqrt (by decide) hn)
  have hex : MatchGrowth.Exclusive G univ := by
    apply forced_exclusive (r := n.sqrt) hj <;> rw [card_univ, Fintype.card_fin]
    · exact hn
    · exact hr
    · exact htwo
    · exact ht
  obtain ⟨A, B, hu, hd, ha, hi, hc, hp⟩ := split_of_exclusive hn hj hex
  have hsize : n = A.card + B.card := by
    rw [← card_union_of_disjoint hd, ← hu, card_univ, Fintype.card_fin]
  have hw : W G (A ∪ B) = cost n n.sqrt + 1 := by rw [← hu, ← terms_succ, ht]
  have lower := coreAverage ha hc hp hsize hr
  have upper := addRows (G := G) hd (charge G A B) (fun _ hs => coreRow hd hi hp hs)
  have complete := forced_clique hd hi hp (hw.le.trans lower)
  have privateSide := forced_private ha hc hp hsize hr (upper.trans hw.le)
  obtain ⟨unique, counts⟩ := owned hc privateSide
  obtain ⟨centers, balance⟩ := balanced_of_equality hn ha hsize counts privateSide
    (le_antisymm (upper.trans hw.le) lower)
  exact ⟨A, B, hu, hd, centers, complete, hi, unique, balance⟩

/-- Above the exceptional small orders, the extremizer exists and is unique
up to graph isomorphism. The existence clause rules out a vacuous implication. -/
theorem unique_extremizer (hn : 9 ≤ n) :
    ∃ G : SimpleGraph (Fin n), Extremal G ∧
      ∀ H : SimpleGraph (Fin n), Extremal H → Nonempty (G ≃g H) := by
  have opt := graph_minimum n (by omega)
  obtain ⟨G, hc, he⟩ := opt.1
  have hG : Extremal G := ⟨hc, fun H hH => he.le.trans (opt.2 ⟨H, hH, rfl⟩)⟩
  refine ⟨G, hG, fun H hH => ?_⟩
  obtain ⟨_, _, hs⟩ := classify hn hG
  obtain ⟨_, _, hs'⟩ := classify hn hH
  exact shape_iso hs hs'

end CliqueMinimum
