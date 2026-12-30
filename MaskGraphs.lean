module

public import MaskDecode

/-! Every graph listed by the mask enumeration is connected on its decoded vertices. -/

@[expose] public section

namespace MaskBridge
open Finset GraphBound

private theorem restrict_rep {G H : SimpleGraph ℕ} {n : ℕ} {g : List (ℕ × ℕ)}
    {U : Finset ℕ} {d : ℕ → Finset ℕ} (h : Rep G n g U d)
    (eq : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j ↔ H.Adj i j) : Rep H n g U d := by
  induction h with
  | nil => exact Rep.nil
  | @step n g U d x m h hx hm ha ih =>
    have sub := subset_insert x U
    refine Rep.step (ih fun i hi j hj => eq i (sub hi) j (sub hj)) hx hm ?_
    intro y hy
    exact (eq x (mem_insert_self _ _) y (sub hy)).symm.trans (ha y hy)

private theorem extend_joined {G H : SimpleGraph ℕ} {U : Finset ℕ} {x z : ℕ}
    (hj : Joined G U) (eq : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j ↔ H.Adj i j)
    (hz : z ∈ U) (hadj : H.Adj x z) : Joined H (insert x U) := by
  refine ⟨⟨x, mem_insert_self _ _⟩, ?_⟩
  rintro S hS ⟨w, hw⟩ hne
  by_cases hall : U ⊆ S
  · have hx : x ∉ S := fun h => hne (Subset.antisymm hS (insert_subset h hall))
    exact ⟨z, hall hz, x, mem_sdiff.mpr ⟨mem_insert_self _ _, hx⟩, hadj.symm⟩
  by_cases hT : (S ∩ U).Nonempty
  · have hproper : S ∩ U ≠ U := fun h => hall (h ▸ inter_subset_left (s₁ := S) (s₂ := U))
    obtain ⟨i, hi, j, hj', e⟩ := hj.2 _ inter_subset_right hT hproper
    obtain ⟨hiS, hiU⟩ := mem_inter.mp hi
    obtain ⟨hjU, hjT⟩ := mem_sdiff.mp hj'
    have hjS : j ∉ S := fun h => hjT (mem_inter.mpr ⟨h, hjU⟩)
    exact ⟨i, hiS, j, mem_sdiff.mpr ⟨mem_insert_of_mem hjU, hjS⟩, (eq i hiU j hjU).mp e⟩
  · have hwx : w = x := (mem_insert.mp (hS hw)).resolve_right
      fun h => hT ⟨w, mem_inter.mpr ⟨hw, h⟩⟩
    have hzS : z ∉ S := fun h => hT ⟨z, mem_inter.mpr ⟨h, hz⟩⟩
    exact ⟨x, hwx ▸ hw, z, mem_sdiff.mpr ⟨mem_insert_of_mem hz, hzS⟩, hadj⟩

theorem realize {n : ℕ} {g : List (ℕ × ℕ)}
    (hn : 1 ≤ n) (hg : g ∈ OeisA402716.graphs n) :
    ∃ (G : SimpleGraph ℕ) (U : Finset ℕ) (d : ℕ → Finset ℕ),
      Rep G n g U d ∧ GraphBound.Joined G U := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    rw [OeisA402716.graphs] at hg
    obtain ⟨g', hg', hl⟩ := List.mem_flatMap.mp hg
    obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hlt, hne⟩ := List.mem_filter.mp hmem
    have hm := List.mem_range.mp hlt
    by_cases hn0 : n = 0
    · subst n
      simp [OeisA402716.graphs] at hg'
      subst g'
      refine ⟨⊥, insert 0 ∅, pushBit 0 0 (fun _ => ∅),
        Rep.step Rep.nil (by simp) hm (by simp), ⟨⟨0, mem_insert_self _ _⟩, ?_⟩⟩
      rintro S hS ⟨y, hy⟩ hproper
      have hy0 : y = 0 := by simpa using hS hy
      subst y
      exact (hproper (Subset.antisymm hS (insert_subset hy (empty_subset _)))).elim
    obtain ⟨G, U, d, h, hj⟩ := ih (by omega) hg'
    have hm0 : m ≠ 0 := by simpa [hn0] using hne
    have hnz : (d m).Nonempty := nonempty_iff_ne_empty.mpr
      fun e => hm0 (h.inj hm (Nat.two_pow_pos _) (e.trans h.zero.symm))
    obtain ⟨z, hz⟩ := hnz
    obtain ⟨x, hx⟩ := U.exists_notMem
    let H := SimpleGraph.fromRel fun i j =>
      (i ≠ x ∧ j ≠ x ∧ G.Adj i j) ∨ (i = x ∧ j ∈ d m)
    have away : ∀ i ∈ U, i ≠ x := fun _ hi e => hx (e ▸ hi)
    have old : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j ↔ H.Adj i j := by
      intro i hi j hj'
      have hix := away i hi
      have hjx := away j hj'
      simp only [H, SimpleGraph.fromRel_adj, ne_eq, hix, hjx, not_false_eq_true, true_and, false_and, or_false]
      exact ⟨fun e => ⟨e.ne, .inl e⟩, fun e => e.2.elim id (fun t => t.symm)⟩
    have new : ∀ y ∈ U, H.Adj x y ↔ y ∈ d m := by
      intro y hy
      simp [H, away y hy, (away y hy).symm]
    have hzU := h.sub m hz
    exact ⟨H, insert x U, pushBit n x d, Rep.step (restrict_rep h old) hx hm new,
      extend_joined hj old hzU ((new z hzU).mpr hz)⟩

end MaskBridge
