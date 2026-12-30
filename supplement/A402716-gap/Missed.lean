module
public import GapDefs
import all Exclusive

/-!
# A missed matching pair forces the second-value lower bound

Use Po-Han Shih's matching reduction and star estimate. At the optimal
number of nonempty rows, a supporting line with exponent shifted by the
number of unused pairs pays for the entire local gap.
-/

@[expose] public section
namespace CliqueMinimum.Second
open GraphBound GraphBound.MatchGrowth Finset
open scoped Classical

/-- The extra term from the empty rows pays for one more balanced row
in the coefficient. The case of one empty row uses the fact that the
balanced load is at least three. -/
private theorem shifted {d e t : ℕ} (hd : 4 ≤ d) (he : 1 ≤ e)
    (hq : 3 ≤ e + 1 + t) : d + 2^t ≤ 2 + e * (d - 2) * 2^t := by
  rcases eq_or_lt_of_le he with h | h
  · subst e
    have ht : 2 ≤ 2^t := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ t by omega)
    have := Nat.mul_le_mul (show 2 ≤ d - 2 by omega) ht
    nlinarith [Nat.sub_add_cancel (show 2 ≤ d by omega)]
  · have h₁ := Nat.mul_le_mul_right (d-2) (show 2 ≤ e from h)
    have h₂ := Nat.one_le_pow t 2 (by decide)
    nlinarith [Nat.mul_le_mul_right (2^t) h₁, Nat.mul_le_mul_left (d-2) h₂,
      Nat.sub_add_cancel (show 2 ≤ d by omega)]

private theorem star_opt {n d e D C : ℕ}
    (hd : 4 ≤ d) (hsq : d*d ≤ n) (he : 1 ≤ e) (hc : d ≤ C)
    (hn : n = 2 * (d + e) + D)
    (ht : ∀ t : ℕ, (D + d) * 2 ^ t ≤ d + C + d * (t * 2 ^ t)) :
    cost n d + localGap n d + d + 1 ≤ 2 ^ (d + e) * (2 + C) := by
  let q := (n-d)/d
  let r := (n-d)%d
  have hr : r < d := Nat.mod_lt _ (by omega)
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by
    have := Nat.mul_le_mul_right d hd
    omega)
  have hdiv : n = d + d*q + r := by
    dsimp [q, r]
    rw [add_assoc, Nat.div_add_mod, Nat.add_sub_of_le (by omega)]
  have hb : (d+r+1)*2^q ≤ 2^(e+1)*(2+C) := by
    rcases lt_or_ge q (e+1) with h | h
    · calc
        _ ≤ (2*(2+C))*2^e :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        _ = _ := by rw [pow_succ]; ring
    obtain ⟨t, hqt⟩ := Nat.exists_eq_add_of_le h
    have hshift := shifted hd he (show 3 ≤ e+1+t by omega)
    have hload : D + d = d + r + e*(d-2) + d*t := by
      rw [hqt] at hdiv
      nlinarith [Nat.sub_add_cancel (show 2 ≤ d by omega)]
    have hl := ht t
    rw [hload] at hl
    have hsmall : (d+r+1)*2^t ≤ 2+C := by nlinarith only [hl,hshift]
    rw [hqt, pow_add, mul_left_comm]
    exact Nat.mul_le_mul_left _ hsmall
  have hlo : d ≤ (d+r)*2^q := by
    simpa using Nat.mul_le_mul (Nat.le_add_right d r) (Nat.one_le_pow q 2 (by decide))
  have hu : 2 + ((d+r)*2^q-d) + 2^q ≤ 2^(e+1)*(2+C) := by
    rw [add_mul, one_mul] at hb
    omega
  have hv := Nat.mul_le_mul_left (2^(d-1)) hu
  have hpow : 2^d = 2^(d-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [mul_add, mul_add, ← hpow, ← mul_assoc, ← pow_add 2 (d-1) (e+1),
    show d-1+(e+1) = d+e by omega] at hv
  have hbound : localGap n d ≤ 2^(d-1)*2^q := bounded hd
  have hstart : d < 2^d := Nat.lt_two_pow_self
  change 2^d - d - 1 + 2^(d-1)*((d+r)*2^q-d) + _ + _ + _ ≤ _
  omega

/-- Retain all positive loads and pad to two rows if necessary, as in
the first-value comparison in `Exclusive`. -/
private theorem star_lower {V : Type*} {A : Finset V} (d : V → ℕ)
    (hz : ∃ i ∈ A, d i = 0) {n : ℕ} (hn : 16 ≤ n)
    (hd : n = 2 * A.card + ∑ i ∈ A, d i) :
    target n n.sqrt + 1 + 2 ≤ 2 ^ A.card * (2 + ∑ i ∈ A, (2 ^ d i - 1)) := by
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
  have ht (t : ℕ) : ((∑ x ∈ A, d x) + T.card) * 2 ^ t ≤
      T.card + (∑ x ∈ A, (2 ^ d x - 1)) + T.card * (t * 2 ^ t) := by
    have hl := (CoverBalance.total t (T.toList.map d)).1
    rw [CoverBalance.splitCost] at hl
    simpa only [CoverBalance.leafChoices, List.map_map, Function.comp_apply, List.length_map,
      length_toList, sum_map_toList, hd', hw] using hl
  have hsplit : A.card = T.card + (A.card - T.card) :=
    (Nat.add_sub_of_le (card_le_card hta)).symm
  rw [hsplit]
  by_cases h : T.card = n.sqrt
  · have hs : 4 ≤ T.card := h.symm ▸ (Nat.le_sqrt.mpr hn : 4 ≤ n.sqrt)
    have hsq : T.card*T.card ≤ n := by rw [h]; exact Nat.sqrt_le n
    have hb := star_opt hs hsq (e := A.card - T.card) (by omega) (by omega) (by omega) ht
    have htar : target n n.sqrt ≤ cost n T.card + localGap n T.card := by
      rw [h]
      exact min_le_right _ _
    omega
  · have hb := compare_loads (n := n) (s := T.card) (e := A.card - T.card)
      (by omega) (by omega) (by omega) (by omega) ht
    have htar : target n n.sqrt ≤ CoverBalance.value n T.card :=
      target_other hn (by omega) (by omega) h
    omega

/-- In the missed-pair case the support including the constant reaches
at least the proposed second value plus one. -/
theorem missed {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 16 ≤ n)
    (hj : Joined G univ) (h : ¬Exclusive G univ) :
    target n n.sqrt + 1 ≤ W G univ := by
  have hu : 2 ≤ (univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨E, g, hm, hg, ha, hz, hd⟩ := avoidPair hj hu h
  rw [card_univ, Fintype.card_fin] at hd
  have hb := star_lower
    (fun p => ((univ \ covered E).filter fun x => g x = p).card) hz hn hd
  exact Nat.le_of_add_le_add_right (hb.trans (stars hj hm.pair hm.sub hm.indep g hg ha))

#print axioms CliqueMinimum.Second.missed
end CliqueMinimum.Second
