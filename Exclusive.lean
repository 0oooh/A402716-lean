module

public import OEIS
import Mathlib.Tactic.Linarith

/-!
An equality case of Po-Han Shih's matching bound for A402716.
The argument uses the supporting line for powers of two directly on the
nonempty loads, padding to two loads if necessary.
-/

@[expose] public section

open GraphBound GraphBound.MatchGrowth Finset

namespace CliqueMinimum

/-- Compare with a clique on the surviving rows. The two extra units in
the star estimate can pay for the two padding rows. -/
private theorem compare_loads {n s e D C : ℕ} (hs : 2 ≤ s) (hc : s ≤ C + 2)
    (he : s = 2 ∨ 1 ≤ e) (hn : n = 2 * (s + e) + D)
    (ht : ∀ t : ℕ, (D + s) * 2 ^ t ≤ s + C + s * (t * 2 ^ t)) :
    CoverBalance.value n s + s + 1 ≤ 2 ^ (s + e) * (2 + C) := by
  let q := (n - s) / s
  let r := (n - s) % s
  have hr : r < s := Nat.mod_lt _ (by omega)
  have hd : n = s + s * q + r := by
    dsimp [q, r]
    rw [add_assoc, Nat.div_add_mod, Nat.add_sub_of_le (by omega)]
  have hb : (s + r) * 2 ^ q ≤ (2 + C) * 2 ^ (e + 1) := by
    rcases lt_or_ge q (e + 1) with h | h
    · rw [pow_succ, mul_comm (2 ^ e) 2, ← mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨t, hq⟩ := Nat.exists_eq_add_of_le h
    have hlin : s - 2 + (s + r) + s * t ≤ D + s := by
      rw [hq] at hd
      rcases he with h | h
      · subst s
        omega
      · nlinarith [Nat.sub_add_cancel hs]
    have hsmall : (s + r) * 2 ^ t ≤ 2 + C := by
      have hlo := Nat.mul_le_mul_left (s - 2) (Nat.one_le_pow t 2 (by decide))
      nlinarith only [Nat.mul_le_mul_right (2 ^ t) hlin, ht t, hlo, Nat.sub_add_cancel hs]
    rw [hq, Nat.add_comm (e + 1), pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hsmall
  have hstart : s < 2 ^ s := Nat.lt_two_pow_self
  have hpow : 2 ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hl : s ≤ (s + r) * 2 ^ q := by
    simpa using Nat.mul_le_mul (Nat.le_add_right s r) (Nat.one_le_pow q 2 (by decide))
  have hu : 2 + ((s + r) * 2 ^ q - s) ≤ (2 + C) * 2 ^ (e + 1) := by omega
  have hv := Nat.mul_le_mul_left (2 ^ (s - 1)) hu
  rw [mul_add, ← hpow, mul_comm (2 + C), ← mul_assoc, ← pow_add,
    show s - 1 + (e + 1) = s + e by omega] at hv
  change 2 ^ s - s - 1 + 2 ^ (s - 1) * ((s + r) * 2 ^ q - s) + s + 1 ≤ _
  omega

/-- Retain every positive load, adding zero loads only to reach two rows. -/
private theorem discard_zeros {V : Type*} {A : Finset V} (d : V → ℕ)
    (hz : ∃ i ∈ A, d i = 0) {n : ℕ} (hn : 9 ≤ n)
    (hd : n = 2 * A.card + ∑ i ∈ A, d i) :
    ∃ s : ℕ, 2 ≤ s ∧ s ≤ n ∧
      CoverBalance.value n s + s + 1 ≤ 2 ^ A.card * (2 + ∑ i ∈ A, (2 ^ d i - 1)) := by
  obtain ⟨i, hi, hzero⟩ := hz
  have ha : 2 ≤ A.card := by
    by_contra h
    have hsing := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (show A.card ≤ ({i} : Finset V).card by simpa using (show A.card ≤ 1 by omega))
    rw [← hsing] at hd
    simp [hzero] at hd
    omega
  let P := A.filter fun x => 0 < d x
  have hp : P ⊆ A := filter_subset _ _
  have hlt : P.card < A.card := card_lt_card ⟨hp, fun h =>
    (Nat.ne_of_gt (mem_filter.mp (h hi)).2) hzero⟩
  obtain ⟨T, hpt, hta, hc⟩ := exists_subsuperset_card_eq hp
    (le_max_left P.card 2) (max_le hlt.le ha)
  have hnull (x) (hx : x ∈ A) (h : x ∉ T) : d x = 0 :=
    Nat.eq_zero_of_not_pos fun hpos => h (hpt (mem_filter.mpr ⟨hx, hpos⟩))
  have hd' : ∑ x ∈ T, d x = ∑ x ∈ A, d x := sum_subset hta hnull
  have hw : ∑ x ∈ T, (2 ^ d x - 1) = ∑ x ∈ A, (2 ^ d x - 1) :=
    sum_subset hta fun x hx h => by simp [hnull x hx h]
  have hpw : P.card ≤ ∑ x ∈ A, (2 ^ d x - 1) := by
    calc
      _ = ∑ _ ∈ P, 1 := by simp
      _ ≤ ∑ x ∈ P, (2 ^ d x - 1) := by
        apply sum_le_sum
        intro x hx
        have := Nat.lt_two_pow_self (n := d x)
        have : 0 < d x := (mem_filter.mp hx).2
        omega
      _ ≤ _ := sum_le_sum_of_subset hp
  have hae : A.card = T.card + (A.card - T.card) := (Nat.add_sub_of_le (card_le_card hta)).symm
  refine ⟨T.card, by omega, by omega, ?_⟩
  rw [hae]
  apply compare_loads (D := ∑ i ∈ A, d i) (by omega) (by omega) (by omega) (by omega)
  intro t
  have ht := (CoverBalance.total t (T.toList.map d)).1
  rw [CoverBalance.splitCost] at ht
  simpa only [CoverBalance.leafChoices, List.map_map, Function.comp_apply, List.length_map,
    length_toList, sum_map_toList, hd', hw] using ht

/-- In an extremal graph, every edge of every maximum matching must have
a free neighbor that touches no other edge of that matching. -/
theorem forced_exclusive {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {r : ℕ} (hj : Joined G U) (hn : 9 ≤ U.card)
    (hr : CoverBalance.leastAt U.card (CoverBalance.value U.card) r)
    (h2 : CoverBalance.value U.card r < CoverBalance.value U.card 2)
    (he : terms G U = CoverBalance.value U.card r) : Exclusive G U := by
  by_contra h
  obtain ⟨E, g, hm, hg, ha, hz, hd⟩ := avoidPair hj (by omega) h
  obtain ⟨s, hs, hsn, hb⟩ := discard_zeros
    (fun p => ((U \ covered E).filter fun x => g x = p).card) hz hn hd
  have hw := hb.trans (stars hj hm.pair hm.sub hm.indep g hg ha)
  rw [← terms_succ, he] at hw
  have := hr.2.2 s (by omega) hsn
  have : s = 2 := by omega
  subst s
  omega

end CliqueMinimum
