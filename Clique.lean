module

public import OEIS

/-!
# Equality in the center count for OEIS A402716

Po-Han Shih's §6 estimates each row indexed by a subset of the centers.
An independent pair gives a strict surplus in its own row, so equality
in the total bound forces the centers to be a clique.
See <https://oeis.org/A402716/a402716.pdf> and the accompanying Lean archive.
-/

@[expose] public section
namespace CliqueMinimum
open GraphBound Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B T : Finset V}

/-- Adjoining the selected centers embeds a row into the corresponding
fiber of the support under intersection with the center set. -/
private theorem row_in_fiber (hd : Disjoint A B) (ht : T ⊆ A) :
    (B.powerset.filter fun Y => coeff G (T ∪ Y) ≠ 0).card ≤
      ((supp G (A ∪ B)).filter fun S => S ∩ A = T).card := by
  apply card_le_card_of_injOn (fun Y => T ∪ Y)
  · intro Y hY
    obtain ⟨hY, hc⟩ := mem_filter.mp hY
    have hy := mem_powerset.mp hY
    refine mem_filter.mpr ⟨mem_supp.mpr ⟨union_subset_union ht hy, hc⟩, ?_⟩
    rw [union_inter_distrib_right, inter_eq_left.mpr ht,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hy), union_empty]
  · have recover {Y : Finset V} (hy : Y ⊆ B) : (T ∪ Y) ∩ B = Y := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hy,
        disjoint_iff_inter_eq_empty.mp (hd.mono_left ht), empty_union]
    intro Y hy Z hz eq
    have cut := congrArg (fun S : Finset V => S ∩ B) eq
    exact (recover (mem_powerset.mp (mem_filter.mp hy).1)).symm.trans
      (cut.trans (recover (mem_powerset.mp (mem_filter.mp hz).1)))

/-- For independent T, the whole of T is a maximal independent set in T.
Shih's choices for this single set already pay a surplus of three. -/
private theorem independent_surplus (hd : Disjoint A B) (hi : Indep G B)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card) (ht : T ⊆ A)
    (hind : Indep G T) (hc : 2 ≤ T.card) :
    (∑ i ∈ T, charge G A B i) + 3 ≤
      (B.powerset.filter fun Y => coeff G (T ∪ Y) ≠ 0).card := by
  have hm : MaximalInd G T T := ⟨Subset.rfl, hind, by simp⟩
  have hin : coreFamily G A B T ⊆ B.powerset.filter (fun Y => coeff G (T ∪ Y) ≠ 0) := by
    intro Y hY
    obtain ⟨hy, hn⟩ := coreFamily_support hd hi ht hm hY
    exact mem_filter.mpr ⟨mem_powerset.mpr hy, hn⟩
  have hx : CoreCharge.surplus T = 3 := ite_eq_left hc
  rw [← hx]
  refine le_trans ?_ ((coreFamily_card ht).trans (card_le_card hin))
  refine CoreCharge.group (fun i => 2^(priv G A B i).card - 1)
    (fun i => (side G B i).card - (priv G A B i).card) ?_
    (fun _ h => sharedPool_bound ht h)
  intro i h
  have hpow : 2^2 ≤ 2^(priv G A B i).card :=
    Nat.pow_le_pow_right (by decide) (hp i (ht h))
  omega

/-- Equality in the summed row estimate leaves no independent pair of centers. -/
theorem forced_clique (hd : Disjoint A B) (hi : Indep G B)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card)
    (he : W G (A ∪ B) ≤ 2^A.card - A.card + 2^(A.card-1) * ∑ i ∈ A, charge G A B i) :
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j := by
  intro i hiA j hjA hij
  by_contra hno
  have ht : ({i,j} : Finset V) ⊆ A := insert_subset hiA (singleton_subset_iff.mpr hjA)
  have hind : Indep G {i,j} := by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy.ne rfl
    · exact hno hxy
    · exact hno hxy.symm
    · exact hxy.ne rfl
  have hsum := card_eq_sum_card_fiberwise (s := supp G (A ∪ B)) (t := A.powerset)
    (f := fun S => S ∩ A) (fun _ _ => mem_powerset.mpr inter_subset_right)
  rw [W, hsum, ← CliqueCoefficients.pure_count A,
    ← CliqueCoefficients.sum_subsets A (charge G A B), ← sum_add_distrib] at he
  apply (not_lt_of_ge he)
  refine sum_lt_sum ?_ ⟨{i,j}, mem_powerset.mpr ht, ?_⟩
  · intro S hs
    have hsA := mem_powerset.mp hs
    exact (coreRow hd hi hp hsA).trans (row_in_fiber hd hsA)
  · have htwo := card_pair_eq_two_iff.mpr hij
    have hstrict := (independent_surplus hd hi hp ht hind htwo.ge).trans (row_in_fiber hd ht)
    rw [htwo, ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
    omega

end CliqueMinimum
end
