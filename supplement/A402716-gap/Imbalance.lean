module

public import GapDefs

/-!
# Excess cost of an unbalanced distribution of private leaves
-/

@[expose] public section
namespace CliqueMinimum.Second
open Finset

private theorem high_excess {u q : ℕ} (h : q + 2 ≤ u) :
    (u+1)*2^q + 2^q ≤ 2^u + q*2^q := by
  have ht := (CoverBalance.tangent (q+1) u).1
  rw [pow_succ] at ht
  linarith [Nat.mul_le_mul_right (2^q) h]

private theorem low_excess {u q : ℕ} (hq : 3 ≤ q) (h : u < q) :
    (u+1)*2^q + 2^(q-1) ≤ 2^u + q*2^q := by
  have hp : 2^q = 2^(q-1)*2 := by rw [← pow_succ,show q-1+1=q by omega]
  have ht := (CoverBalance.tangent (q-1) u).1
  rw [hp]
  linarith [Nat.mul_le_mul_right (2^(q-1)) (show u+1 ≤ q by omega),
    congrArg (· * 2^(q-1)) (show q-1+1=q by omega)]

/-- A high entry costs at least a whole power of two over the tangent.
If there is only one unit of slack below the upper level, a low entry
forces a high entry elsewhere. -/
theorem imbalance {α : Type} {A : Finset α} {d q b : ℕ} (hd : 4 ≤ d) (hq : 3 ≤ q)
    (hb : b < d) (hA : A.card = d) (s : α → ℕ) (hs : ∑ i ∈ A, s i = d*q+b)
    (hu : ¬ ∀ i ∈ A, s i = q ∨ s i = q+1) :
    (d+b)*2^q + (if b = d-1 then 2^q else 2^(q-1)) ≤ ∑ i ∈ A, 2^(s i) := by
  classical
  let t := if b = d-1 then 2^q else 2^(q-1)
  have witness : ∃ i ∈ A, (s i+1)*2^q + t ≤ 2^(s i) + q*2^q := by
    by_cases hh : ∃ i ∈ A, q+2 ≤ s i
    · obtain ⟨i,hi,h⟩ := hh
      refine ⟨i,hi,le_trans (Nat.add_le_add_left ?_ _) (high_excess h)⟩
      unfold t
      split
      · exact le_rfl
      · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    push Not at hh hu
    obtain ⟨i,hi,h⟩ := hu
    have hl : s i < q := by specialize hh i hi; omega
    have hslack : b < d-1 := by
      refine lt_of_le_of_ne (Nat.le_sub_one_of_lt hb) ?_
      intro he
      have hv : (∑ j ∈ A, (s j + if j = i then 2 else 0)) ≤ ∑ _j ∈ A, (q+1) := by
        refine sum_le_sum fun j hj => ?_
        split
        · subst j; omega
        · specialize hh j hj; omega
      simp [sum_add_distrib,hi,hs,hA,mul_add] at hv
      omega
    exact ⟨i,hi,by simpa [t,hslack.ne] using low_excess hq hl⟩
  obtain ⟨i,hi,h⟩ := witness
  have hv : (∑ j ∈ A, ((s j+1)*2^q + if j = i then t else 0)) ≤
      ∑ j ∈ A, (2^(s j) + q*2^q) := by
    refine sum_le_sum fun j _ => ?_
    split
    · subst j; exact h
    · rw [add_zero]; exact (CoverBalance.tangent q (s j)).1
  rw [sum_add_distrib,← sum_mul,sum_add_distrib] at hv
  simp [sum_add_distrib,hi,hs,hA] at hv
  change (d+b)*2^q + t ≤ _
  linarith

#print axioms imbalance

end CliqueMinimum.Second
