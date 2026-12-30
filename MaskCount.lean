module

public import MaskSum

/-! From independent-set sums to the number of nonzero monomials, excluding the constant. -/
@[expose] public section

namespace MaskBridge
open Finset GraphBound CliqueCoefficients
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
  {g : List (ℕ × ℕ)} {U : Finset V} {d : ℕ → Finset V}

private theorem nz (G : SimpleGraph V) (S : Finset V) :
    coef (fun T => 1 - avoid G T) S ≠ 0 ↔ S ≠ ∅ ∧ alt (avoid G) S ≠ 0 := by
  have eq : coef (fun A => 1 - avoid G A) S = coef (fun _ => 1) S - coeff G S := by
    simp only [coeff, coef, alt, mul_sub, sum_sub_distrib]
  rw [eq, coef_const]
  by_cases hs : S = ∅
  · simp [hs, coeff_empty]
  simp [hs, coeff, coef]

/-- The computed support count is exactly the count on the represented graph. -/
theorem Rep.count (h : Rep G n g U d) :
    OeisA402716.terms n g = GraphBound.terms G U := by
  let L := (List.range (2 ^ n)).filter fun s => s != 0 && OeisA402716.alternating g s != 0
  have hn : L.Nodup := List.nodup_range.filter _
  have mem (s : ℕ) : s ∈ L.toFinset ↔
      s < 2 ^ n ∧ s ≠ 0 ∧ OeisA402716.alternating g s ≠ 0 := by simp [L]
  have hz (s : ℕ) (hs : s < 2 ^ n) : d s = ∅ ↔ s = 0 := by
    rw [← h.zero]
    exact ⟨h.inj hs (Nat.two_pow_pos _), congrArg d⟩
  change L.length = _
  rw [← List.toFinset_card_of_nodup hn]
  unfold GraphBound.terms
  apply card_bij (fun s _ => d s)
  · intro s hs
    obtain ⟨hlt, hne, ha⟩ := (mem s).mp hs
    rw [mem_filter, mem_powerset, nz, ne_eq, hz s hlt, ← h.alternating_eq]
    exact ⟨h.sub s, hne, ha⟩
  · intro a ha b hb hab
    exact h.inj ((mem a).mp ha).1 ((mem b).mp hb).1 hab
  · intro S hS
    obtain ⟨hsub, hc⟩ := mem_filter.mp hS
    rw [← h.all] at hsub
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hsub
    have ht := mem_range.mp hs
    rw [nz, ne_eq, hz s ht, ← h.alternating_eq] at hc
    exact ⟨s, (mem s).mpr ⟨ht,hc⟩, rfl⟩

end MaskBridge
