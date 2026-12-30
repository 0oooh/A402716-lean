module

public import MaskDecode

/-! Every connected graph occurs after ordering its vertices along connected prefixes. -/
@[expose] public section

namespace MaskBridge
open Finset GraphBound OeisA402716
open scoped Classical

private theorem grow_prefix {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (k : ℕ) (hk : k ≤ n) :
    ∃ g ∈ graphs k, ∃ U d, Rep G k g U d := by
  induction k with
  | zero => exact ⟨[], by simp [graphs], _, _, Rep.nil⟩
  | succ k ih =>
    obtain ⟨g,hg,U,d,h⟩ := ih (by omega)
    have hx : ∃ x ∉ U, k = 0 ∨ ∃ y ∈ U, G.Adj x y := by
      have hne : U ≠ univ := by
        intro e
        have := h.size
        rw [e, card_univ, Fintype.card_fin] at this
        omega
      by_cases hk0 : k = 0
      · obtain ⟨x, hx⟩ := not_forall.mp (mt eq_univ_of_forall hne)
        exact ⟨x, hx, Or.inl hk0⟩
      have hU : U.Nonempty := card_pos.mp (by rw [h.size]; omega)
      obtain ⟨y,hy,x,hx,hxy⟩ := ((joined_univ G).mpr hc).2 U (subset_univ _) hU hne
      exact ⟨x, (mem_sdiff.mp hx).2, Or.inr ⟨y, hy, hxy.symm⟩⟩
    obtain ⟨x,hx,hconn⟩ := hx
    have hit : U.filter (G.Adj x) ∈ (range (2 ^ k)).image d := by
      rw [h.all, mem_powerset]
      exact filter_subset _ _
    obtain ⟨m,hm,hset⟩ := mem_image.mp hit
    have hlt := mem_range.mp hm
    have hgood : k = 0 ∨ m ≠ 0 := by
      rcases hconn with h0 | ⟨y, hy, ha⟩
      · exact Or.inl h0
      right
      rintro rfl
      have hh : y ∈ d 0 := hset.symm ▸ mem_filter.mpr ⟨hy, ha⟩
      simp [h.zero] at hh
    refine ⟨(2 ^ k, m)::g, ?_, _, _, Rep.step h hx hlt ?_⟩
    · rw [graphs]
      refine List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨m, ?_, rfl⟩⟩
      simpa [hlt] using hgood
    · intro y hy
      simp [hset, hy]

theorem encode {n : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected) :
    ∃ g ∈ graphs n, ∃ d, Rep G n g univ d := by
  obtain ⟨g,hg,U,d,h⟩ := grow_prefix hc n le_rfl
  have e : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [h.size])
  exact ⟨g, hg, d, e ▸ h⟩

end MaskBridge
