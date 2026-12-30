module
public import Complete
import all Eight
/-!
# Three different extremal trees at order eight

The parent maps realize the partitions 3, 2+1, and 1+1+1.
Coverage of all isomorphism classes is handled separately.
-/
@[expose] public section
namespace CliqueMinimum.Second
open GraphBound GraphBound.OEIS Finset MaskBridge

private abbrev middle := tree fun i => if i ≤ 4 then 0 else if i ≤ 6 then 1 else 2

theorem three_eight :
    ∃ A B C : SimpleGraph (Fin 8), Extremal A ∧ Extremal B ∧ Extremal C ∧
      IsEmpty (A ≃g B) ∧ IsEmpty (A ≃g C) ∧ IsEmpty (B ≃g C) := by
  refine ⟨doubleStar,middle,subdivided,?_,?_,?_,?_,different,?_⟩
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
  · have h0 := Rep.nil (G := middle)
    have h1 := Rep.step (x := 0) (m := 0) h0 (by decide) (by decide) (by decide +kernel)
    have h2 := Rep.step (x := 1) (m := 1) h1 (by decide) (by decide) (by decide +kernel)
    have h3 := Rep.step (x := 2) (m := 1) h2 (by decide) (by decide) (by decide +kernel)
    have h4 := Rep.step (x := 3) (m := 1) h3 (by decide) (by decide) (by decide +kernel)
    have h5 := Rep.step (x := 4) (m := 1) h4 (by decide) (by decide) (by decide +kernel)
    have h6 := Rep.step (x := 5) (m := 2) h5 (by decide) (by decide) (by decide +kernel)
    have h7 := Rep.step (x := 6) (m := 2) h6 (by decide) (by decide) (by decide +kernel)
    have h8 := Rep.step (x := 7) (m := 4) h7 (by decide) (by decide) (by decide +kernel)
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
  · have h : ∀ i, doubleStar.degree i ≠ 2 := by decide +kernel
    have h' : middle.degree 2 = 2 := by decide +kernel
    exact ⟨fun f => h (f.symm 2) ((f.symm.degree_eq 2).trans h')⟩
  · have h : ∀ i, subdivided.degree i ≠ 3 := by decide +kernel
    have h' : middle.degree 1 = 3 := by decide +kernel
    exact ⟨fun f => h (f 1) ((f.degree_eq 1).trans h')⟩

#print axioms three_eight
end CliqueMinimum.Second
