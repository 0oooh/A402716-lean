module

public import Classification
public import MaskCount

/-! The two nonisomorphic trees here show that the uniqueness threshold is sharp. -/

@[expose] public section

namespace CliqueMinimum
open GraphBound GraphBound.OEIS Finset MaskBridge

/-- Edges point to the parent before symmetrization. The root points to itself. -/
private abbrev tree (p : Fin 8 → Fin 8) := SimpleGraph.fromRel fun x y => p x = y

private theorem tree_connected {p : Fin 8 → Fin 8} (hp : ∀ i, p (p i) = 0) :
    (tree p).Connected := by
  have step (x : Fin 8) : (tree p).Reachable x (p x) := by
    by_cases e : x = p x
    · exact e ▸ (SimpleGraph.Reachable.rfl (G := tree p) (u := x))
    · exact SimpleGraph.Adj.reachable (G := tree p) ⟨e, .inl rfl⟩
  apply ((tree p).connected_iff_exists_forall_reachable).mpr
  refine ⟨0, fun i => ?_⟩
  rw [← hp i]
  exact ((step i).trans (step (p i))).symm

-- Centers 0 and 1. Vertices 2, 3, 4 are leaves of 0 and 5, 6, 7 are leaves of 1.
private abbrev doubleStar := tree fun i => if i ≤ 4 then 0 else 1

-- Center 0 with neighbors 1, 2, 3, 4. Vertices 1, 2, 3 each carry one leaf.
private abbrev subdivided := tree fun i => if i ≤ 4 then 0 else i - 4

private theorem different : IsEmpty (doubleStar ≃g subdivided) := by
  have h : ∀ i, doubleStar.degree i ≠ 2 := by decide +kernel
  have h' : subdivided.degree 1 = 2 := by decide +kernel
  exact ⟨fun f => h (f.symm 1) ((f.symm.degree_eq 1).trans h')⟩

private theorem achieves {G : SimpleGraph (Fin 8)} {g : List (ℕ × ℕ)}
    {U : Finset (Fin 8)} {d : ℕ → Finset (Fin 8)}
    (hc : G.Connected) (h : Rep G 8 g U d) (he : OeisA402716.terms 8 g = 29) :
    Extremal G := by
  have hu : U = univ := (card_eq_iff_eq_univ _).mp (h.size.trans (Fintype.card_fin 8).symm)
  have hv : monomials G = cost 8 (Nat.sqrt 8) := by
    rw [monomials_eq, ← hu, ← h.count, he]
    decide +kernel
  exact ⟨hc, fun H hH => hv.le.trans ((graph_minimum 8 (by decide)).2 ⟨H, hH, rfl⟩)⟩

/-- Uniqueness up to isomorphism fails at order eight. -/
theorem eight :
    ∃ G H : SimpleGraph (Fin 8), Extremal G ∧ Extremal H ∧ IsEmpty (G ≃g H) := by
  refine ⟨doubleStar, subdivided, ?_, ?_, different⟩
  · have h0 := Rep.nil (G := doubleStar)
    have h1 := Rep.step (x := 0) (m := 0) h0 (by decide) (by decide) (by decide +kernel)
    have h2 := Rep.step (x := 1) (m := 1) h1 (by decide) (by decide) (by decide +kernel)
    have h3 := Rep.step (x := 2) (m := 1) h2 (by decide) (by decide) (by decide +kernel)
    have h4 := Rep.step (x := 3) (m := 1) h3 (by decide) (by decide) (by decide +kernel)
    have h5 := Rep.step (x := 4) (m := 1) h4 (by decide) (by decide) (by decide +kernel)
    have h6 := Rep.step (x := 5) (m := 2) h5 (by decide) (by decide) (by decide +kernel)
    have h7 := Rep.step (x := 6) (m := 2) h6 (by decide) (by decide) (by decide +kernel)
    have h8 := Rep.step (x := 7) (m := 2) h7 (by decide) (by decide) (by decide +kernel)
    exact achieves (tree_connected (by decide +kernel)) h8 (by decide +kernel)
  · have h0 := Rep.nil (G := subdivided)
    have h1 := Rep.step (x := 0) (m := 0) h0 (by decide) (by decide) (by decide +kernel)
    have h2 := Rep.step (x := 1) (m := 1) h1 (by decide) (by decide) (by decide +kernel)
    have h3 := Rep.step (x := 2) (m := 1) h2 (by decide) (by decide) (by decide +kernel)
    have h4 := Rep.step (x := 3) (m := 1) h3 (by decide) (by decide) (by decide +kernel)
    have h5 := Rep.step (x := 4) (m := 1) h4 (by decide) (by decide) (by decide +kernel)
    have h6 := Rep.step (x := 5) (m := 2) h5 (by decide) (by decide) (by decide +kernel)
    have h7 := Rep.step (x := 6) (m := 4) h6 (by decide) (by decide) (by decide +kernel)
    have h8 := Rep.step (x := 7) (m := 8) h7 (by decide) (by decide) (by decide +kernel)
    exact achieves (tree_connected (by decide +kernel)) h8 (by decide +kernel)

end CliqueMinimum
