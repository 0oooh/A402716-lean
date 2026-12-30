module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Evaluating the clique minimum for OEIS A402716

For a fixed order n, compare the balanced costs for k and k + 1 centers.
Their difference first increases weakly and then decreases weakly. The
comparison reverses exactly at (k + 1)², except for ties at n = 2, 3.

The cost is the integer expression in Po-Han Shih's reduction
<https://oeis.org/A402716/a402716.pdf>. No graph theorem is imported here.
-/

@[expose] public section
namespace CliqueMinimum

/-- Support size of the balanced construction, excluding the constant. -/
def cost (n k : ℕ) : ℕ :=
  2 ^ k - k - 1 + 2 ^ (k - 1) * ((k + (n - k) % k) * 2 ^ ((n - k) / k) - k)

private theorem spec {n k q r : ℕ} (he : n = k + k * q + r) (hr : r < k) :
    cost n k + k + 1 + 2 ^ (k - 1) * k =
      2 ^ k + 2 ^ (k - 1) * ((k + r) * 2 ^ q) := by
  have hx : n - k = k * q + r := by omega
  have hd : (n - k) / k = q := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have hm : (n - k) % k = r := by rw [Nat.mod_eq_sub_mul_div, hd]; omega
  have h₁ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₂ : k ≤ (k + r) * 2 ^ q := by nlinarith [Nat.lt_two_pow_self (n := q)]
  unfold cost
  rw [hd, hm, Nat.mul_sub]
  have := Nat.mul_le_mul_left (2 ^ (k - 1)) h₂
  omega

private theorem step {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    cost (n+1) k = cost n k + 2 ^ (k - 1 + (n - k) / k) := by
  let q := (n - k) / k
  let r := (n - k) % k
  have he : n = k + k * q + r := by
    dsimp [q, r]
    rw [add_assoc, Nat.div_add_mod, Nat.add_sub_of_le hn]
  have hr : r < k := Nat.mod_lt _ hk
  have h := spec he hr
  rw [pow_add]
  by_cases hc : r + 1 < k
  · have h' := spec (n := n+1) (q := q) (by omega) hc
    change cost (n+1) k = cost n k + 2 ^ (k-1) * 2 ^ q
    nlinarith only [h, h']
  · have h' := spec (n := n+1) (q := q+1) (by nlinarith) (show 0 < k from hk)
    rw [pow_succ] at h'
    have e : r + 1 = k := by omega
    change cost (n+1) k = cost n k + 2 ^ (k-1) * 2 ^ q
    nlinarith only [h, h', congrArg (fun t => 2 ^ (k-1) * t * 2 ^ q) e]

/-- A lower bound for the cost increase past the optimal clique size.
It is positive for clique sizes at least two. -/
def gap (k : ℕ) := min 1 (k - 1)

private theorem gap_bound (k : ℕ) : gap k + 1 ≤ 2 ^ (k-1) := by
  have := Nat.lt_two_pow_self (n := k-1)
  unfold gap
  omega

private theorem initial {k : ℕ} (hk : 1 ≤ k) :
    cost (k+1) k + gap k ≤ cost (k+1) (k+1) := by
  have := gap_bound k
  rw [step hk le_rfl]
  simp only [cost, Nat.sub_self, Nat.zero_mod, Nat.zero_div, pow_zero, add_zero, mul_one,
    mul_zero, pow_succ]
  have := Nat.lt_two_pow_self (n := k)
  have he : 2 ^ k = 2 ^ (k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  omega

private theorem crossing {k : ℕ} (hk : 1 ≤ k) :
    cost (k*(k+2)) k + gap k ≤ cost (k*(k+2)) (k+1) ∧
    cost ((k+1)*(k+1)) (k+1) < cost ((k+1)*(k+1)) k := by
  have h₁ := spec (n := k*(k+2)) (q := k+1) (by ring) (show 0 < k from hk)
  have h₂ := spec (n := k*(k+2)) (q := k-1) (k := k+1)
    (by have h : k-1+1 = k := by omega
        nlinarith) (Nat.lt_succ_self k)
  have hp : 2 ^ k = 2 ^ (k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have ht : k < 2 ^ k := Nat.lt_two_pow_self
  have hu : 0 < 2 ^ (k-1) := by positivity
  have hm := Nat.mul_le_mul_left (2 ^ (k-1)) (show k+1 ≤ 2 ^ k from ht)
  rw [pow_succ, hp] at h₁
  rw [pow_succ, Nat.add_sub_cancel, hp] at h₂
  rw [hp] at hm
  constructor
  · nlinarith only [h₁, h₂, hu, hm, gap_bound k]
  · rw [show (k+1)*(k+1) = k*(k+2)+1 by ring,
      step (show 1 ≤ k+1 by omega) (by nlinarith), step hk (by nlinarith)]
    have ha : (k*(k+2)-k)/k = k+1 :=
      by
        rw [show k*(k+2) = (k+1)*k + k by ring, Nat.add_sub_cancel]
        exact Nat.div_eq_of_lt_le le_rfl (by nlinarith)
    have hb : (k*(k+2)-(k+1))/(k+1) = k-1 := by
      have e : k*(k+2) = (k-1)*(k+1)+k+(k+1) := by
        have h : k-1+1 = k := by omega
        nlinarith
      rw [e, Nat.add_sub_cancel]
      exact Nat.div_eq_of_lt_le (by omega) (by nlinarith)
    rw [ha, hb, Nat.add_sub_cancel, pow_add, pow_add, pow_succ, hp]
    nlinarith only [h₁,h₂,Nat.zero_le (k * 2 ^ (k-1))]

private theorem quotient {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (n - k) / k + 1 = n / k := by
  simpa only [Nat.sub_add_cancel hn] using (Nat.add_div_right (n-k) hk).symm

private theorem before {k n : ℕ} (hk : 1 ≤ k) (hn : k+1 ≤ n) (ht : n < k*(k+1)) :
    cost (n+1) k + cost n (k+1) ≤ cost (n+1) (k+1) + cost n k := by
  have hp : 1 ≤ k+1 := by omega
  have hv : n / (k+1) < k := (Nat.div_lt_iff_lt_mul hp).mpr ht
  have hu : n / k < n / (k+1) + 2 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n/(k+1)))
    nlinarith
  rw [step hk (by omega), step hp hn, add_right_comm, add_right_comm (cost n (k+1)), add_comm (cost n k)]
  apply Nat.add_le_add_left
  apply Nat.pow_le_pow_right (by decide)
  have := quotient hk (show k ≤ n by omega)
  have := quotient hp hn
  omega

private theorem after {k n : ℕ} (hk : 1 ≤ k) (ht : k*(k+1) ≤ n) :
    cost (n+1) (k+1) + cost n k ≤ cost (n+1) k + cost n (k+1) := by
  have hp : 1 ≤ k+1 := by omega
  have hn : k+1 ≤ n := by nlinarith
  have hv : k ≤ n / (k+1) := (Nat.le_div_iff_mul_le hp).mpr ht
  have hu : n / (k+1) + 1 ≤ n / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    have := (Nat.le_div_iff_mul_le hp).mp (le_refl (n/(k+1)))
    nlinarith
  rw [step hp hn, step hk (by omega), add_right_comm, add_right_comm (cost n k),
    add_comm (cost n (k+1))]
  apply Nat.add_le_add_left
  apply Nat.pow_le_pow_right (by decide)
  have := quotient hk (show k ≤ n by omega)
  have := quotient hp hn
  omega

theorem above_sqrt {k n : ℕ} (hk : 1 ≤ k) (hn : k+1 ≤ n) (hs : n < (k+1)*(k+1)) :
    cost n k + gap k ≤ cost n (k+1) := by
  by_cases h : n ≤ k*(k+1)
  · induction n, hn using Nat.le_induction with
    | base => exact initial hk
    | succ n hn ih =>
      have := before hk hn (by omega)
      exact by omega
  · have hb : n ≤ k*(k+2) := by nlinarith
    induction hb using Nat.decreasingInduction with
    | self => exact (crossing hk).1
    | of_succ n hn' ih =>
      have := after hk (show k*(k+1) ≤ n by omega)
      have ht : n+1 < (k+1)*(k+1) := by nlinarith
      omega

theorem below_sqrt {k n : ℕ} (hk : 1 ≤ k) (hs : (k+1)*(k+1) ≤ n) :
    cost n (k+1) < cost n k := by
  induction n, hs using Nat.le_induction with
  | base => exact (crossing hk).2
  | succ n hn ih =>
    have := after hk (show k*(k+1) ≤ n by nlinarith)
    omega

/-- A balanced clique with floor(sqrt n) centers attains the minimum. -/
theorem sqrt_optimal (n : ℕ) (hn : 1 ≤ n) :
    ∀ k, 1 ≤ k → k ≤ n → cost n n.sqrt ≤ cost n k := by
  intro k hk hkn
  rcases le_total k n.sqrt with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      have := below_sqrt hk ((Nat.mul_self_le_mul_self h).trans (Nat.sqrt_le n))
      exact (ih (by omega) ((Nat.succ_le_of_lt h).trans (Nat.sqrt_le_self n))).trans this.le
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      have hp := (Nat.sqrt_pos.mpr hn).trans_le h
      have hs := (Nat.lt_succ_sqrt n).trans_le (Nat.mul_self_le_mul_self (Nat.succ_le_succ h))
      exact (ih hp (by omega)).trans ((Nat.le_add_right _ _).trans (above_sqrt hp hkn hs))

/-- For n ≥ 4, no other clique size attains the same minimum. -/
theorem unique_size {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (he : cost n k = cost n n.sqrt) : k = n.sqrt := by
  have hopt := sqrt_optimal n (by omega)
  rcases lt_trichotomy k n.sqrt with h | h | h
  · have a := below_sqrt hk ((Nat.mul_self_le_mul_self h).trans (Nat.sqrt_le n))
    have b := hopt (k+1) (by omega) ((Nat.succ_le_of_lt h).trans (Nat.sqrt_le_self n))
    omega
  · exact h
  · have hd : 2 ≤ n.sqrt := by
      by_contra! hd
      have := Nat.lt_succ_sqrt n
      nlinarith
    obtain _ | k := k
    · omega
    have hb : n < (k+1)*(k+1) :=
      (Nat.lt_succ_sqrt n).trans_le (Nat.mul_self_le_mul_self (by omega))
    have ha := above_sqrt (show 1 ≤ k by omega) hkn hb
    have := hopt k (by omega) (by omega)
    unfold gap at ha
    omega

end CliqueMinimum
