module

public import MaskDecode

/-! The mask recurrence computes the alternating sum of independent subsets. -/
@[expose] public section

namespace MaskBridge

open Finset GraphBound
open CliqueCoefficients (alt alt_insert filterPowerset)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- When a vertex is selected, only subsets avoiding all its neighbors contribute. -/
private theorem select_vertex {x : V} {S M : Finset V}
    (ha : ∀ y ∈ S, G.Adj x y ↔ y ∈ M) :
    alt (fun T => avoid G (insert x T)) S = alt (avoid G) (S \ M) := by
  classical
  have hd : S \ M = S.filter fun y => y ∉ M := by
    ext y
    rw [mem_sdiff, mem_filter]
  unfold alt
  rw [hd, ← filterPowerset, sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have ht := mem_powerset.mp hT
  by_cases h : ∀ y ∈ T, y ∉ M
  · dsimp only
    rw [ite_eq_left h, ← singleton_union]
    congr 1
    apply avoid_union (by simp [Indep])
    intro y hy z hz e
    rw [mem_singleton.mp hz] at e
    exact h y hy ((ha y (ht hy)).mp e.symm)
  · have hn : ¬ Indep G (insert x T) := by
      intro hi
      apply h
      intro y hy hm
      exact hi x (mem_insert_self _ _) y (mem_insert_of_mem hy) ((ha y (ht hy)).mpr hm)
    simp [h, avoid, hn]

theorem Rep.alternating_eq {n : ℕ} {g : List (ℕ × ℕ)} {U : Finset V} {d : ℕ → Finset V}
    (h : Rep G n g U d) (s : ℕ) :
    OeisA402716.alternating g s = alt (avoid G) (d s) := by
  induction h generalizing s with
  | nil => simp [OeisA402716.alternating, alt, avoid, Indep]
  | @step n g U d x m h hx _ ha ih =>
    rw [OeisA402716.alternating, pushBit]
    split
    · exact ih s
    · have hf : x ∉ d s := fun ht => hx (h.sub s ht)
      rw [alt_insert _ hf, ih, ih, h.diff, select_vertex (M := d m) (fun y hy => ha y (h.sub s hy))]

end MaskBridge
