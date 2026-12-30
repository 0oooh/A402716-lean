module

public import GapDefs
import all Imbalance
import all Private

/-!
# Charge surplus forced by two centers with a common neighbor
-/
@[expose] public section
namespace CliqueMinimum.Second
open GraphBound Finset
open scoped Classical

private theorem growth {q t : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) :
    2*2^t+2^q ≤ t*2^q+4 := by
  induction t, ht using Nat.le_induction with
  | base => simp; omega
  | succ t ht ih =>
    have le : 2^(t+1) ≤ 2^q := Nat.pow_le_pow_right (by decide) htq
    rw [pow_succ] at le ⊢
    rw [Nat.succ_mul t]
    specialize ih (by omega)
    omega

private theorem shared_tangent {s z q : ℕ} (hz : 2 ≤ z) (hs : z ≤ s) :
    (s+z+2)*2^q + (if z < s then 2^q-2 else 0) ≤
      2*((2^z-1)*2^(s-z))+2 + 2*(q*2^q) := by
  have a := (CoverBalance.tangent q s).1
  have b := (CoverBalance.tangent q z).1
  have c := (charge_slack hz hs).1
  rw [show s+z+2=s+1+(z+1) by omega,Nat.add_mul]
  split
  · rename_i hlt
    by_cases hh : q+2 ≤ s
    · have h := high_excess hh
      omega
    have f := growth (show 1 ≤ s-z by omega) (show s-z ≤ q by omega)
    have t : (s-z)*2^q+(z+1)*2^q=(s+1)*2^q := by
      rw [← Nat.add_mul,show s-z+(z+1)=s+1 by omega]
    have l : (2^z-1)*2^(s-z)+2^(s-z)=2^s := by
      have hz1 : (2^z-1).succ = 2^z := by have := Nat.two_pow_pos z; omega
      rw [← Nat.succ_mul (2^z-1),hz1,
          ← pow_add,Nat.add_sub_of_le hs]
    have : 2 ≤ 2^q := le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · omega

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}

theorem charge_lower (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card) :
    (A.card + B.card%A.card)*2^(B.card/A.card) ≤ (∑ i ∈ A, charge G A B i)+A.card := by
  have h : (∑ i ∈ A, (2^(side G B i).card + 2^(priv G A B i).card)) ≤
      ∑ i ∈ A, (2*charge G A B i+2) :=
    sum_le_sum fun i hi => (charge_slack (hp i hi)
      (card_le_card (show priv G A B i ⊆ side G B i from fun _ h => (mem_priv.mp h).1))).1
  conv at h =>
    rhs
    rw [sum_add_distrib,← mul_sum, sum_const,smul_eq_mul]
  have := double_tangent hc
  omega

theorem shared_charge (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card)
    {i j y : Fin n} (iA : i ∈ A) (jA : j ∈ A) (ne : i ≠ j) (yb : y ∈ B)
    (iy : G.Adj i y) (jy : G.Adj j y) :
    (A.card + B.card%A.card)*2^(B.card/A.card) + (2^(B.card/A.card)-2) ≤
      (∑ i ∈ A, charge G A B i) + A.card := by
  let q := B.card/A.card
  let s := fun k => (side G B k).card
  let z := fun k => (priv G A B k).card
  let bonus := fun k => if z k < s k then 2^q-2 else 0
  have sub (k : Fin n) : priv G A B k ⊆ side G B k := fun _ h => (mem_priv.mp h).1
  have strict (k : Fin n) (ky : G.Adj k y) : z k < s k := by
    refine card_lt_card ⟨sub k, fun h => ?_⟩
    have hm := (mem_priv.mp (h (mem_side.mpr ⟨yb,ky⟩))).2
    exact ne ((hm i iA iy).trans (hm j jA jy).symm)
  have pair : ({i,j} : Finset (Fin n)) ⊆ A := insert_subset iA (singleton_subset_iff.mpr jA)
  have two : 2*(2^q-2) ≤ ∑ k ∈ A, bonus k := by
    refine le_trans ?_ (sum_le_sum_of_subset (f := bonus) pair)
    rw [sum_pair ne]
    simp only [bonus,ite_eq_left (strict i iy),ite_eq_left (strict j jy),two_mul,le_refl]
  have h : (∑ k ∈ A, ((s k+z k+2)*2^q + bonus k)) ≤
      ∑ k ∈ A, (2*charge G A B k+2 + 2*(q*2^q)) :=
    sum_le_sum fun k hk => shared_tangent (hp k hk) (card_le_card (sub k))
  conv at h =>
    rhs
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,
        sum_const,smul_eq_mul,mul_left_comm A.card 2]
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_const,smul_eq_mul] at h
  have hcount : 2*B.card ≤ ∑ k ∈ A, (s k+z k) := double_count hc
  have hdiv : B.card % A.card + A.card * q = B.card := Nat.mod_add_div _ _
  have h' := Nat.mul_le_mul_right (2^q) (show
      2 * (A.card + B.card % A.card) + 2 * (A.card * q) ≤
      (∑ k ∈ A, (s k+z k)) + A.card * 2 by omega)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at h'
  change (A.card + B.card%A.card)*2^q + (2^q-2) ≤ _
  omega

#print axioms charge_lower
#print axioms shared_charge

end CliqueMinimum.Second

