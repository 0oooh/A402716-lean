module
public import GapDefs

/-!
# Balanced cliques and a one-leaf transfer for the second support value

Realize both lists of private leaf counts using Po-Han Shih's
`GraphBound.realizeList` construction and its relabeling theorem.
-/

@[expose] public section
namespace CliqueMinimum.Second
open GraphBound
open scoped Classical

private theorem list_build {n m : ℕ} (ys : List ℕ)
    (hv : CoverBalance.valid n ys) (ht : CoverBalance.terms ys = m) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ GraphBound.OEIS.monomials G = m := by
  obtain ⟨hc, hj, he⟩ := realizeList n ys hv
  obtain ⟨G, hg, hw⟩ := relabel _ hc hj
  exact ⟨G, (joined_univ G).mp hg, (GraphBound.OEIS.monomials_eq G).trans
    (hw.trans (he.trans ht))⟩

/-- Every admissible number of centers admits the balanced construction. -/
theorem balanced_build {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ GraphBound.OEIS.monomials G = cost n k := by
  obtain ⟨ys, hl, hs, ht⟩ := CoverBalance.realize k (n-k) hk
  exact list_build ys ⟨by omega, by omega⟩ ht

/-- If at least two balanced loads equal the smaller value, move a leaf
from one to the other. The support increases by the stated local gap. -/
theorem shift_build {n d : ℕ} (hd : 4 ≤ d) (hn : d*d ≤ n) (hr : (n-d)%d ≠ d-1) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧
      GraphBound.OEIS.monomials G = cost n d + localGap n d := by
  let q := (n-d)/d
  let r := (n-d)%d
  have hdn : d ≤ n := by nlinarith
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by
    have := Nat.mul_le_mul_right d hd
    omega)
  have hr' : r ≤ d-2 := by
    have hlt : r < d := Nat.mod_lt _ (by omega)
    change r ≠ d-1 at hr
    omega
  have hdiv : n = d + d*q + r := by
    dsimp [q, r]
    rw [add_assoc, Nat.div_add_mod, Nat.add_sub_of_le hdn]
  let rest := CoverBalance.balanced (d-2) q r
  obtain ⟨hl, hs, ht⟩ : rest.length = d-2 ∧ rest.sum = (d-2)*q+r ∧
      CoverBalance.cost rest = (d-2+r)*2^q := CoverBalance.attain _ _ _ hr'
  let ys := (q+1) :: (q-1) :: rest
  have hlen : ys.length = d := by simp only [ys, List.length_cons, hl]; omega
  have hv : CoverBalance.valid n ys := by
    refine ⟨by omega, ?_⟩
    rw [hlen]
    simp only [ys, List.sum_cons, hs]
    nlinarith [Nat.sub_add_cancel hq, Nat.sub_add_cancel (show 2 ≤ d by omega)]
  have hcost : CoverBalance.cost ys = (d+r)*2^q + 2^(q-1) := by
    change 2^(q+1) + (2^(q-1) + CoverBalance.cost rest) = _
    rw [ht, pow_succ]
    nlinarith [Nat.sub_add_cancel (show 2 ≤ d by omega)]
  have hleaf : CoverBalance.leafChoices ys = ((d+r)*2^q-d) + 2^(q-1) := by
    rw [CoverBalance.splitCost, hlen] at hcost
    have hbase : d ≤ (d+r)*2^q := by
      simpa using Nat.mul_le_mul (Nat.le_add_right d r) (Nat.one_le_pow q 2 (by decide))
    omega
  apply list_build ys hv
  have hgap : localGap n d = 2^(d-1)*2^(q-1) := by
    simp only [localGap, ite_eq_right hr, ← pow_add]
    change 2^(d+q-2) = _
    congr 1
    omega
  rw [CoverBalance.terms, hlen, hleaf, mul_add, ← add_assoc, hgap]
  rfl

#print axioms CliqueMinimum.Second.balanced_build
#print axioms CliqueMinimum.Second.shift_build
end CliqueMinimum.Second
