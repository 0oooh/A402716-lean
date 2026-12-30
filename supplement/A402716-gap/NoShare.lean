module

public import Rows
public import ShapeValue
public import Attain
public import Imbalance

/-!
# Lower bound when every leaf has a unique owner

For an unbalanced allocation the exponential sum already yields the desired
gap. If the allocation is balanced, the strict inequality at the minimum
forces a missing edge among the centers.
-/

@[expose] public section
namespace CliqueMinimum.Second
open GraphBound Finset
open scoped Classical

private theorem local_le_imbalance {n d : ℕ} (hd : 4 ≤ d) (hq : 3 ≤ (n-d)/d) :
    localGap n d ≤ 2^(d-1) *
      (if (n-d)%d = d-1 then 2^((n-d)/d) else 2^((n-d)/d-1)) := by
  by_cases h : (n-d)%d = d-1
  · rw [ite_eq_left h]
    exact bounded hd
  · simp only [localGap, ite_eq_right h, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem imbalance_value {n d w : ℕ} (hd : 4 ≤ d) (hq : 3 ≤ (n-d)/d)
    (h : (d+(n-d)%d)*2^((n-d)/d) +
      (if (n-d)%d = d-1 then 2^((n-d)/d) else 2^((n-d)/d-1)) ≤ w+d) :
    cost n d + localGap n d + 1 ≤ 2^d-d + 2^(d-1)*w := by
  have hbase : d ≤ (d+(n-d)%d)*2^((n-d)/d) := by
    simpa using Nat.mul_le_mul (Nat.le_add_right d ((n-d)%d))
      (Nat.one_le_pow ((n-d)/d) 2 (by decide))
  have hv : ((d+(n-d)%d)*2^((n-d)/d)-d) +
      (if (n-d)%d = d-1 then 2^((n-d)/d) else 2^((n-d)/d-1)) ≤ w := by omega
  have he := Nat.mul_le_mul_left (2^(d-1)) hv
  rw [mul_add] at he
  have hg := local_le_imbalance hd hq
  have ht : d < 2^d := Nat.lt_two_pow_self
  unfold cost
  omega

/-- If no leaf is shared and the minimum is missed, either the leaf counts
are unbalanced or some pair of centers is not adjacent. -/
theorem no_share {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hn : 16 ≤ n) (hu : univ = A ∪ B) (hd : Disjoint A B) (hi : Indep G B)
    (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, side G B i = priv G A B i)
    (hp2 : ∀ i ∈ A, 2 ≤ (priv G A B i).card)
    (ha : A.card = n.sqrt) (hlt : cost n n.sqrt < GraphBound.OEIS.monomials G) :
    cost n n.sqrt + localGap n n.sqrt + 1 ≤ W G (A ∪ B) := by
  let d := n.sqrt
  let q := (n-d)/d
  let b := (n-d)%d
  have hd4 : 4 ≤ d := Nat.le_sqrt.mpr hn
  have hq : 3 ≤ q := three hd4 (Nat.sqrt_le n)
  have hb : b < d := Nat.mod_lt _ (by omega)
  have hsize : n = A.card + B.card := by
    rw [← card_union_of_disjoint hd, ← hu, card_univ, Fintype.card_fin]
  obtain ⟨hunique, hsum⟩ := owned hc hp
  change A.card = d at ha
  by_cases hbal : ∀ i ∈ A, (side G B i).card = q ∨ (side G B i).card = q+1
  · have hmiss : ¬∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j := by
      intro hcl
      have sh : Shape G A B n.sqrt ((n-n.sqrt)/n.sqrt) :=
        ⟨hu, hd, ha, hcl, hi, hunique, hbal⟩
      exact hlt.ne (shape_value hn sh).symm
    push Not at hmiss
    obtain ⟨i, hia, j, hja, hne, hno⟩ := hmiss
    have hpq : ∀ i ∈ A, q ≤ (priv G A B i).card := by
      intro i h
      rw [← hp i h]
      rcases hbal i h with e|e <;> omega
    have hm := missing_rows hd hi hq hpq (by omega) hia hja hne hno
    have hl : cost n n.sqrt + 1 ≤
        2^A.card - A.card + 2^(A.card-1) * ∑ i ∈ A, charge G A B i :=
      coreAverage (card_pos.mp (by omega)) hc hp2 hsize (sqrt_leastAt n (by omega))
    have hg : localGap n n.sqrt ≤ 2^(A.card-1) * 2^q := by
      rw [ha]
      exact bounded hd4
    omega
  · have hs : ∑ i ∈ A, (side G B i).card = d*q+b := by
      rw [hsum]
      dsimp only [q, b]
      rw [Nat.div_add_mod]
      omega
    have him := imbalance hd4 hq hb ha (fun i => (side G B i).card) hs hbal
    have hw : (∑ i ∈ A, 2^(side G B i).card) = (∑ i ∈ A, charge G A B i) + d := by
      calc
        _ = ∑ i ∈ A, (charge G A B i + 1) := by
          refine sum_congr rfl fun i h => ?_
          simp only [charge, ← hp i h, Nat.sub_self, pow_zero, mul_one]
          exact (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm
        _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ha]
    rw [hw] at him
    have hr := addRows (G := G) hd (charge G A B) (fun _ ht => coreRow hd hi hp2 ht)
    rw [ha] at hr
    exact (imbalance_value hd4 hq him).trans hr

#print axioms no_share


end CliqueMinimum.Second
