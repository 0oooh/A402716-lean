module

public import OEIS

/-!
# Equality in the charge bound

We use the private and shared counts of Po-Han Shih, *Minimum support of an
idempotent edge polynomial*, §§6–7. Counting twice at each covered vertex
lets us apply Shih's tangent inequality to two lists of degrees directly.
-/

@[expose] public section

open GraphBound Finset

namespace CliqueMinimum

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}

/-- Each covered vertex has either two incident centers or a single private incidence. -/
private theorem double_count (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y) :
    2 * B.card ≤ ∑ i ∈ A, ((side G B i).card + (priv G A B i).card) := by
  classical
  let w (y i : V) : ℕ :=
    (if y ∈ side G B i then 1 else 0) + (if y ∈ priv G A B i then 1 else 0)
  calc
    2 * B.card = ∑ _y ∈ B, 2 := by simp [mul_comm]
    _ ≤ ∑ y ∈ B, ∑ i ∈ A, w y i := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨i, hi, hiy⟩ := hc y hy
      have hs : y ∈ side G B i := mem_side.mpr ⟨hy, hiy⟩
      by_cases h : ∀ j ∈ A, G.Adj j y → j = i
      · have hp : y ∈ priv G A B i := mem_priv.mpr ⟨hs, h⟩
        exact (show 2 ≤ w y i by simp only [w, ite_eq_left hs, ite_eq_left hp]; decide).trans
          (single_le_sum (f := w y) (fun _ _ => Nat.zero_le _) hi)
      · obtain ⟨j, hj, hjy, hne⟩ : ∃ j ∈ A, G.Adj j y ∧ j ≠ i := by
          by_contra h'
          exact h fun j hj hjy => Classical.byContradiction fun hn => h' ⟨j, hj, hjy, hn⟩
        have ht : y ∈ side G B j := mem_side.mpr ⟨hy, hjy⟩
        have hj' : ({j, i} : Finset V) ⊆ A := insert_subset hj (singleton_subset_iff.mpr hi)
        refine le_trans ?_ (sum_le_sum_of_subset (f := w y) hj')
        rw [sum_pair hne]
        simp only [w, ite_eq_left hs, ite_eq_left ht]
        omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have hs : B.filter (· ∈ side G B i) = side G B i := by ext; simp
      have hp : B.filter (· ∈ priv G A B i) = priv G A B i := by ext; simp [and_assoc]
      simp only [w, sum_add_distrib, ← card_filter, hs, hp]

/-- The slack in the pointwise estimate is $(2^z-2)(2^{s-z}-1)$. -/
private theorem charge_slack {z s : ℕ} (hz : 2 ≤ z) (hs : z ≤ s) :
    2^s + 2^z ≤ 2 * ((2^z - 1) * 2^(s-z)) + 2 ∧
    (z < s → 2^s + 2^z < 2 * ((2^z - 1) * 2^(s-z)) + 2) := by
  have hk : 2 < 2^z := lt_of_le_of_lt hz Nat.lt_two_pow_self
  have hm : 1 ≤ 2^(s-z) := Nat.two_pow_pos _
  have hu := Nat.mul_le_mul_left (2^z - 2) hm
  have he : 2^z * 2^(s-z) = 2^s := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [Nat.mul_one, Nat.sub_mul, he] at hu
  rw [Nat.sub_mul, he, Nat.one_mul]
  refine ⟨by omega, fun h => ?_⟩
  have hv := Nat.mul_lt_mul_of_pos_left
    (show 1 < 2^(s-z) from Nat.one_lt_two_pow (by omega)) (show 0 < 2^z - 2 by omega)
  rw [Nat.mul_one, Nat.sub_mul, he] at hv
  omega

private theorem double_tangent (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y) :
    2 * ((A.card + B.card % A.card) * 2^(B.card / A.card)) ≤
      ∑ i ∈ A, (2^(side G B i).card + 2^(priv G A B i).card) := by
  let q := B.card / A.card
  let s := fun i => (side G B i).card
  let z := fun i => (priv G A B i).card
  have h : (∑ i ∈ A, (s i + z i + 2) * 2^q) ≤
      ∑ i ∈ A, (2^(s i) + 2^(z i) + 2 * (q * 2^q)) := by
    refine sum_le_sum fun i _ => ?_
    have h₁ := (CoverBalance.tangent q (s i)).1
    have h₂ := (CoverBalance.tangent q (z i)).1
    rw [show s i + z i + 2 = (s i + 1) + (z i + 1) by omega, Nat.add_mul]
    omega
  conv at h =>
    rhs
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_left_comm A.card 2]
  rw [← sum_mul, sum_add_distrib, sum_const, smul_eq_mul] at h
  have hcount : 2 * B.card ≤ ∑ i ∈ A, (s i + z i) := double_count hc
  have hdiv : B.card % A.card + A.card * q = B.card := Nat.mod_add_div _ _
  have h' := Nat.mul_le_mul_right (2^q) (show
      2 * (A.card + B.card % A.card) + 2 * (A.card * q) ≤
      (∑ i ∈ A, (s i + z i)) + A.card * 2 by omega)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc] at h'
  exact Nat.le_of_add_le_add_right (h'.trans h)

/-- Equality forces every covered neighbor to be private to its unique center. -/
theorem forced_private {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {n r : ℕ}
    (ha : A.Nonempty) (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card)
    (hn : n = A.card + B.card)
    (hr : CoverBalance.leastAt n (CoverBalance.value n) r)
    (he : 2^A.card - A.card + 2^(A.card-1) * ∑ i ∈ A, charge G A B i ≤
      CoverBalance.value n r + 1) :
    ∀ i ∈ A, side G B i = priv G A B i := by
  intro i hi
  by_contra hne
  have hs (j : V) : priv G A B j ⊆ side G B j := fun _ h => (mem_priv.mp h).1
  have hlt : (priv G A B i).card < (side G B i).card :=
    card_lt_card ⟨hs i, fun h => hne (Subset.antisymm h (hs i))⟩
  have h : (∑ j ∈ A, (2^(side G B j).card + 2^(priv G A B j).card)) <
      ∑ j ∈ A, (2 * charge G A B j + 2) :=
    sum_lt_sum (fun j hj => (charge_slack (hp j hj) (card_le_card (hs j))).1)
      ⟨i, hi, (charge_slack (hp i hi) (card_le_card (hs i))).2 hlt⟩
  conv at h =>
    rhs
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
  have h₁ := lt_of_le_of_lt (double_tangent hc) h
  have h₂ := hr.2.2 A.card (card_pos.mpr ha) (by omega)
  unfold CoverBalance.value CoverBalance.target at h₂ he
  rw [show n - A.card = B.card by omega] at h₂
  have hbase := Nat.le_mul_of_pos_right (A.card + B.card % A.card)
    (Nat.two_pow_pos (B.card / A.card))
  have h₃ := Nat.mul_lt_mul_of_pos_left
    (show (A.card + B.card % A.card) * 2^(B.card / A.card) - A.card <
      ∑ j ∈ A, charge G A B j by omega) (Nat.two_pow_pos (A.card - 1))
  have h₄ : A.card < 2^A.card := Nat.lt_two_pow_self
  omega

end CliqueMinimum
