module
public import UpperBuild
public import SharedBuild

/-!
# Attaining the second-value target for A402716
-/

@[expose] public section
namespace CliqueMinimum.Second

/-- The smaller balanced leaf count is at least three in the range of interest. -/
theorem three {n d : ℕ} (hd : 4 ≤ d) (hn : d*d ≤ n) : 3 ≤ (n-d)/d := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
  have := Nat.mul_le_mul_right d hd
  omega

private theorem attain_min {n a b : ℕ}
    (ha : ∃ G : SimpleGraph (Fin n), G.Connected ∧ GraphBound.OEIS.monomials G = a)
    (hb : ∃ G : SimpleGraph (Fin n), G.Connected ∧ GraphBound.OEIS.monomials G = b) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ GraphBound.OEIS.monomials G = min a b := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- Both adjacent clique sizes and the local change admit witnesses.
The exceptional remainder uses a shared leaf. -/
theorem attain {n : ℕ} (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ GraphBound.OEIS.monomials G = target n n.sqrt := by
  let d := n.sqrt
  have hd : 4 ≤ d := Nat.le_sqrt.mpr hn
  have hs : d*d ≤ n := Nat.sqrt_le n
  have hdn : d+1 ≤ n := by nlinarith
  unfold target
  refine attain_min (attain_min (balanced_build (by omega) (by omega))
    (balanced_build (by omega) (by omega))) ?_
  by_cases hr : (n-d)%d = d-1
  · have he : n = d + d*((n-d)/d) + (d-1) := by
      rw [← hr, add_assoc, Nat.div_add_mod, Nat.add_sub_of_le (by omega)]
    change ∃ G : SimpleGraph (Fin n), G.Connected ∧
      GraphBound.OEIS.monomials G = cost n d + localGap n d
    simp only [localGap, ite_eq_left hr]
    exact shared_build hd (three hd hs) he
  · exact shift_build hd hs hr

#print axioms CliqueMinimum.Second.three
#print axioms CliqueMinimum.Second.attain
end CliqueMinimum.Second
