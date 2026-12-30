module
public import ChargeBounds
public import NoShare
public import Missed
public import GapArithmetic

/-!
# The second distinct number of monomials in the A402716 problem

The first value is excluded by a strict inequality. The results are
stated for both the polynomial on connected graphs and the mask program.
-/
@[expose] public section
namespace CliqueMinimum.Second
open GraphBound GraphBound.OEIS GraphBound.MatchGrowth Finset
open scoped Classical

variable {n : ℕ}

theorem lower_second (hn : 16 ≤ n) {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hlt : cost n n.sqrt < monomials G) : target n n.sqrt ≤ monomials G := by
  have hj := (joined_univ G).mpr hconn
  suffices h : target n n.sqrt + 1 ≤ W G univ by
    rw [← terms_succ,← monomials_eq] at h
    exact Nat.le_of_succ_le_succ h
  by_cases he : Exclusive G univ
  · obtain ⟨A,B,hu,hd,ha,hi,hc,hp⟩ := split_of_exclusive (by omega) hj he
    have h : n = A.card + B.card := by
      rw [← card_union_of_disjoint hd,← hu,card_univ,Fintype.card_fin]
    rw [hu]
    by_cases hs : A.card = n.sqrt
    · apply le_trans (Nat.add_le_add_right (min_le_right _ _) 1)
      by_cases owned : ∀ i ∈ A, side G B i = priv G A B i
      · exact no_share hn hu hd hi hc owned hp hs hlt
      · exact has_share hn h hd hi hc hp hs owned
    · exact (Nat.add_le_add_right (target_other hn (card_pos.mpr ha) (by omega) hs) 1).trans
        (fixed_floor h hd hi hc hp)
  · exact missed hn hj he

/-- The second distinct support size over all connected simple graphs. -/
theorem second_value (hn : 16 ≤ n) :
    IsLeast {w : ℕ | cost n n.sqrt < w ∧
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ monomials G = w} (runner n) := by
  rw [← target_eq_runner hn]
  refine ⟨⟨target_strict hn,attain hn⟩,?_⟩
  rintro _ ⟨hlt,G,hconn,rfl⟩
  exact lower_second hn hconn hlt

/-- The four cases of the gap are also valid with the original bit masks. -/
theorem second_masks (hn : 16 ≤ n) :
    IsLeast {w : ℕ | OeisA402716.a n < w ∧
      ∃ g ∈ OeisA402716.graphs n, OeisA402716.terms n g = w}
      (OeisA402716.a n + formula n.sqrt (n-n.sqrt*n.sqrt)) := by
  rw [OeisA402716.exact_value n (by omega)]
  change IsLeast ({w : ℕ | cost n n.sqrt < w} ∩
    {w : ℕ | ∃ g ∈ OeisA402716.graphs n, OeisA402716.terms n g = w}) (runner n)
  rw [MaskBridge.candidates n (by omega)]
  exact second_value hn

theorem nineteen :
    IsLeast {w : ℕ | 427 < w ∧
      ∃ G : SimpleGraph (Fin 19), G.Connected ∧ monomials G = w} 487 := by
  have h := second_value (show 16 ≤ 19 by decide)
  have sq : Nat.sqrt 19 = 4 := le_antisymm
    (by by_contra! he; have := Nat.le_sqrt.mp (show 5 ≤ Nat.sqrt 19 by omega);omega)
    (Nat.le_sqrt.mpr (by decide))
  unfold runner at h
  rw [sq,show cost 19 4 = 427 by unfold cost;decide,
      show 427 + formula 4 (19-4*4) = 487 by unfold formula;decide] at h
  exact h

#print axioms lower_second
#print axioms second_value
#print axioms second_masks
#print axioms nineteen
end CliqueMinimum.Second

