module
public import SecondValue
import all GapArithmetic

/-!
# The closed form of the first value and the three-candidate proposition
-/
@[expose] public section
namespace CliqueMinimum.Second
open GraphBound.OEIS

/-- Equation (1), with negative terms moved to the other side. -/
theorem minimum_formula {n : ℕ} (hn : 1 ≤ n) :
    let d := n.sqrt
    let t := n - d*d
    OeisA402716.a n + d + 1 + d*2^(d-1) =
      (d+t+(t-d))*2^(2*d-2) + 2^d := by
  let d := n.sqrt
  let t := n-d*d
  let a := 2^(2*d-2)
  let b := 2^(d-1)
  have hd : 1 ≤ d := Nat.sqrt_pos.mpr hn
  have sq : d*d ≤ n := Nat.sqrt_le n
  have hh : n = d*d+t := by dsimp [t];omega
  have ht : t ≤ 2*d := by
    have h : n < (d+1)*(d+1) := Nat.lt_succ_sqrt n
    nlinarith
  have he : 2^d = 2*b := by unfold b;rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [OeisA402716.exact_value _ hn]
  change cost n d + d + 1 + d*b = (d+t+(t-d))*a + 2^d
  rcases le_total t d with hl|hl
  · have e := line (n:=n) (k:=d) (q:=d-1) (r:=t) (a:=a) (b:=b)
      (by rw [hh,Nat.mul_sub, mul_one];have : d ≤ d*d := by nlinarith
          omega) hl hd (by unfold a;congr 1;omega) rfl
    rw [Nat.sub_eq_zero_of_le hl]
    nlinarith
  · have e := line (n:=n) (k:=d) (q:=d) (r:=t-d) (a:=2*a) (b:=b)
      (by omega) (by omega) hd (by unfold a;rw [← pow_succ'];congr 1;omega) rfl
    have htd : t-d+d=t := by omega
    nlinarith

/-- Proposition 6 before the comparison of the three candidates. -/
theorem second_candidates {n : ℕ} (hn : 16 ≤ n) :
    IsLeast {w : ℕ | cost n n.sqrt < w ∧
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ monomials G = w} (target n n.sqrt) := by
  rw [target_eq_runner hn]
  exact second_value hn

#print axioms minimum_formula
#print axioms second_candidates
end CliqueMinimum.Second

