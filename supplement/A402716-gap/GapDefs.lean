module
public import Complete
import all Optimal

/-!
# Second distinct support value for the A402716 graph problem
-/

@[expose] public section
namespace CliqueMinimum.Second
open scoped Classical

def localGap (n d : ℕ) : ℕ :=
  let q := (n-d)/d
  if (n-d)%d = d-1 then 2^(d-2)*(2^(q+1)-1) else 2^(d+q-2)

def target (n d : ℕ) : ℕ :=
  min (min (cost n (d-1)) (cost n (d+1))) (cost n d + localGap n d)

def formula (d t : ℕ) : ℕ :=
  let A := 2^(2*d-2)
  let B := 2^(d-2)
  if t ≤ d-2 then (d-1)*B+1 else
  if t = d-1 then A-B else
  if t ≤ 2*d-2 then A else 2*A-2*d*B-1

def runner (n : ℕ) : ℕ := cost n n.sqrt + formula n.sqrt (n-n.sqrt*n.sqrt)

theorem local_pos {n d : ℕ} (_hd : 4 ≤ d) : 0 < localGap n d := by
  unfold localGap
  dsimp only
  split
  · have := Nat.one_lt_two_pow (Nat.succ_ne_zero ((n-d)/d))
    exact Nat.mul_pos (by positivity) (by omega)
  · positivity

theorem bounded {n d : ℕ} (hd : 4 ≤ d) :
    localGap n d ≤ 2^(d-1)*2^((n-d)/d) := by
  unfold localGap
  dsimp only
  split
  · refine (Nat.mul_le_mul_left (2^(d-2)) (Nat.sub_le _ _)).trans ?_
    rw [← pow_add,← pow_add,show d-2+((n-d)/d+1) = d-1+(n-d)/d by omega]
  · rw [← pow_add]
    generalize (n-d)/d = q
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem target_other {n k : ℕ} (hn : 16 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hne : k ≠ n.sqrt) : target n n.sqrt ≤ cost n k := by
  have hd : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hc := Nat.sqrt_le n
  rcases lt_or_gt_of_ne hne with l|l
  · suffices ge : ∀ j, k ≤ j → j < n.sqrt → cost n j ≤ cost n k from
      (min_le_of_left_le (min_le_left _ _)).trans (ge (n.sqrt-1) (by omega) (by omega))
    intro j kj
    induction j, kj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j kj ih =>
      intro jj
      exact (below_sqrt (by omega : 1 ≤ j)
        ((Nat.mul_self_le_mul_self jj.le).trans hc)).le.trans (ih (by omega))
  · have ge : ∀ j, n.sqrt+1 ≤ j → j ≤ n → cost n (n.sqrt+1) ≤ cost n j := by
      intro j dj
      induction j, dj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j dj ih =>
        intro jn
        have sq : n < (j+1)*(j+1) := lt_of_not_ge (fun a => by
          have := Nat.le_sqrt.mpr a; omega)
        exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans
          (above_sqrt (by omega : 1 ≤ j) jn sq))
    exact (min_le_of_left_le (min_le_right _ _)).trans (ge k l hkn)

#print axioms CliqueMinimum.Second.local_pos
#print axioms CliqueMinimum.Second.bounded
#print axioms CliqueMinimum.Second.target_other
end CliqueMinimum.Second
