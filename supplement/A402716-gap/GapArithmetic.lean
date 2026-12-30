module
public import GapDefs
import all Optimal

@[expose] public section
namespace CliqueMinimum.Second
variable {d n t : ℕ}

private theorem line {k q r a b : ℕ} (h : n = k + k*q + r) (hr : r ≤ k)
    (hk : 1 ≤ k) (ha : 2^(k-1+q) = a) (hb : 2^(k-1) = b) :
    cost n k + k + 1 + b*k = 2*b+(k+r)*a := by
  have two : 2^k = 2*b := by
    rw [← hb, ← pow_succ', Nat.sub_add_cancel hk]
  rcases hr.eq_or_lt with eq|lt
  · have e := spec (n := n) (k := k) (q := q+1) (r := 0)
      (by rw [h,eq];ring) (by omega)
    rw [← hb,← ha,pow_add,eq]
    rw [two,← hb,pow_succ] at e
    nlinarith
  · have e := spec h lt
    rw [two,← hb] at e
    rw [← hb,← ha,pow_add]
    nlinarith

private theorem tangent {k q r a b : ℕ} (h : n = k + k*q + r)
    (hk : 1 ≤ k) (ha : 2^(k-1+q) = a) (hb : 2^(k-1) = b) :
    2*b+(k+r)*a ≤ cost n k + k + 1 + b*k := by
  subst n
  induction r with
  | zero => exact (line rfl (by omega) hk ha hb).ge
  | succ r ih =>
    have hq : q ≤ (k+k*q+r-k)/k :=
      (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm q k]; omega)
    have ge : a ≤ 2^(k-1+(k+k*q+r-k)/k) :=
      ha ▸ Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hq _)
    rw [← add_assoc (k+k*q) r 1,step hk (by omega)]
    nlinarith

private theorem center (hd : 4 ≤ d) (hn : n = d*d+t) (ht : t ≤ 2*d)
    {a b : ℕ} (ha : 2^(2*d-2) = a) (hb : 2^(d-2) = b) :
    cost n d + d + 1 + 2*b*d = 4*b+(d+t+(t-d))*a := by
  have he : 2^(d-1) = 2*b := by rw [← hb,← pow_succ',show d-2+1=d-1 by omega]
  rcases le_total t d with hl|hl
  · rw [Nat.sub_eq_zero_of_le hl,add_zero, show 4*b = 2*(2*b) by ring]
    exact line (q := d-1) (by rw [hn,Nat.mul_sub, mul_one];have : d ≤ d*d := by nlinarith
                              omega) hl (by omega) (by rw [← ha];congr 1;omega) he
  · have e := line (n := n) (k := d) (q := d) (r := t-d) (a := 2*a)
      (by omega) (by omega) (by omega)
      (by rw [← ha,← pow_succ'];congr 1;omega) he
    have hh : t-d+d=t := by omega
    nlinarith

private theorem right (hd : 4 ≤ d) (hn : n = d*d+t) (ht : t ≤ 2*d)
    {a b : ℕ} (ha : 2^(2*d-2) = a) (hb : 2^(d-2) = b) :
    cost n (d+1) + 2*d*b + 1 = cost n d + 2*a := by
  have he : 2^(d+1-1) = 4*b := by
    rw [← hb,show 4*2^(d-2) = 2^(d-2+2) by rw [pow_add];ring]
    congr 1;omega
  have c := center hd hn ht ha hb
  rcases le_total t d with hl|hl
  · have e := line (n := n) (k := d+1) (q := d-2) (r := t+1)
      (by have h : d-2+2=d := by omega
          nlinarith) (by omega) (by omega)
      (by rw [← ha];congr 1;omega : 2^(d+1-1+(d-2))=a) he
    rw [Nat.sub_eq_zero_of_le hl] at c
    nlinarith
  · have e := line (n := n) (k := d+1) (q := d-1) (r := t-d) (a := 2*a)
      (by have h : d-1+1=d := by omega
          have l : t-d+d=t := by omega
          nlinarith) (by omega) (by omega)
      (by rw [← ha,← pow_succ'];congr 1;omega) he
    have hh : t-d+d=t := by omega
    nlinarith

private theorem left (hd : 4 ≤ d) (hn : n = d*d+t) (ht : t ≤ 2*d)
    {a b : ℕ} (ha : 2^(2*d-2) = a) (hb : 2^(d-2) = b) :
    (t ≤ d-2 → cost n (d-1) = cost n d + (d-1)*b + 1) ∧
    (t = d-1 → cost n d + a ≤ cost n (d-1)) ∧
    (d ≤ t → cost n d + 2*a ≤ cost n (d-1)) := by
  have c := center hd hn ht ha hb
  have he : 2^(d-1-1) = b := by rw [← hb];congr 1
  have dd : d-1+1=d := by omega
  constructor
  · intro l
    have e := line (n := n) (k := d-1) (q := d) (r := t+1)
      (by nlinarith) (by omega) (by omega)
      (by rw [← ha];congr 1;omega : 2^(d-1-1+d)=a) he
    rw [Nat.sub_eq_zero_of_le (show t ≤ d by omega)] at c
    nlinarith
  by_cases l : t < d-1
  · omega
  have hh : t+2-d+d=t+2 := by omega
  have e := tangent (n := n) (k := d-1) (q := d+1) (r := t+2-d) (a := 2*a)
    (by nlinarith) (by omega)
    (by rw [← ha,← pow_succ'];congr 1;omega) he
  constructor
  · intro l'
    rw [Nat.sub_eq_zero_of_le (show t ≤ d by omega)] at c
    nlinarith
  · intro l'
    have ht' : t-d+d=t := by omega
    nlinarith

private theorem local_cases (hd : 4 ≤ d) (hn : n = d*d+t) (ht : t ≤ 2*d)
    {a b : ℕ} (ha : 2^(2*d-2) = a) (hb : 2^(d-2) = b) :
    (t ≤ d-2 → 2*localGap n d = a) ∧
    (t = d-1 → localGap n d + b = a) ∧
    (d ≤ t → t ≤ 2*d-2 → localGap n d = a) ∧
    (2*d-1 ≤ t → 2*a ≤ localGap n d + b) := by
  have splitQR (q r : ℕ) (eq : n = d + d*q + r) (lt : r < d) :
      localGap n d = if r = d-1 then b*(2^(q+1)-1) else 2^(d+q-2) := by
    have hx : n-d=d*q+r := by omega
    have hq : (n-d)/d=q := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    have hr : (n-d)%d=r := by rw [Nat.mod_eq_sub_mul_div,hq]; omega
    simp [localGap,hq,hr,hb]
  have ee (q : ℕ) : b*(2^(q+1)-1)+b=2^(d-2+(q+1)) := by
    rw [pow_add 2 (d-2), hb, Nat.mul_sub, mul_one, Nat.sub_add_cancel (by
        simpa using Nat.mul_le_mul_left b (Nat.one_le_pow (q+1) 2 (by omega)))]
  have dd : d-1+1=d := by omega
  by_cases l : t < d
  · rw [splitQR (d-1) t (by nlinarith) l]
    have HH : 2*(2^(d+(d-1)-2)) = a := by rw [← ha,← pow_succ'];congr 1;omega
    have HH' := ee (d-1)
    rw [show d-2+(d-1+1)=2*d-2 by omega,ha] at HH'
    split <;> omega
  by_cases l' : t < 2*d
  · rw [splitQR d (t-d) (by omega) (by omega)]
    have HH : 2^(d+d-2) = a := by rw [← ha];congr 1;omega
    have HH' := ee d
    rw [show d-2+(d+1)=2*d-2+1 by omega,pow_succ' (2:ℕ) (2*d-2),ha] at HH'
    split <;> omega
  · rw [splitQR (d+1) 0 (by nlinarith) (by omega)]
    split
    · omega
    have HH : 2^(d+(d+1)-2) = 2*a := by rw [← ha,← pow_succ'];congr 1;omega
    omega

theorem target_formula (hd : 4 ≤ d) (hn : n = d*d+t) (ht : t ≤ 2*d) :
    target n d = cost n d + formula d t := by
  let a := 2^(2*d-2)
  let b := 2^(d-2)
  have ha : 2^(2*d-2) = a := rfl
  have hb : 2^(d-2) = b := rfl
  have mul : a=b*2^d := by rw [← ha,← hb,← pow_add];congr 1;omega
  have power : 2*d+2 ≤ 2^d := by
    clear ha hb mul hn ht a b
    induction d, hd using Nat.le_induction with
    | base => decide
    | succ d hd ih => rw [pow_succ]; omega
  have pos : 1 ≤ b := Nat.two_pow_pos _
  have big : 2*d*b+2*b ≤ a := by nlinarith [Nat.mul_le_mul_right b power]
  have hrel : (d-1)*b+b=d*b := by rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  have dbl : 2*d*b=2*(d*b) := by ring
  obtain ⟨l₁,l₂,l₃⟩ := left hd hn ht ha hb
  obtain ⟨u₁,u₂,u₃,u₄⟩ := local_cases hd hn ht ha hb
  have r := right hd hn ht ha hb
  unfold target formula
  dsimp only
  rw [ha,hb]
  by_cases l : t ≤ d-2
  · rw [ite_eq_left l, min_eq_left (show cost n (d-1) ≤ cost n (d+1) by omega), min_eq_left (by omega)]
    omega
  rw [ite_eq_right l]
  by_cases l' : t = d-1
  · rw [ite_eq_left l', min_eq_right (le_min (by omega) (by omega))]
    omega
  rw [ite_eq_right l']
  by_cases l'' : t ≤ 2*d-2
  · rw [ite_eq_left l'', min_eq_right (le_min (by omega) (by omega))]
    omega
  rw [ite_eq_right l'', min_eq_right (show cost n (d+1) ≤ cost n (d-1) by omega), min_eq_left (by omega)]
  omega

theorem target_eq_runner (hn : 16 ≤ n) : target n n.sqrt = runner n := by
  have hh := Nat.sqrt_le n
  have ht : n < (n.sqrt+1)*(n.sqrt+1) := lt_of_not_ge fun h => by
    have := Nat.le_sqrt.mpr h
    omega
  apply target_formula (Nat.le_sqrt.mpr hn) (by omega)
  nlinarith [Nat.sub_add_cancel hh]

theorem target_strict (hn : 16 ≤ n) : cost n n.sqrt < target n n.sqrt := by
  have hd : 4 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have h := Nat.sqrt_le n
  have st (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hne : k ≠ n.sqrt) :
      cost n n.sqrt < cost n k := by
    have eq := unique_size (n := n) (k := k) (by omega) hk hkn
    have hopt := sqrt_optimal n (by omega)
    apply lt_of_le_of_ne
    · exact hopt k hk hkn
    · exact fun q => hne (eq q.symm)
  have le := Nat.sqrt_le_self n
  exact lt_min (lt_min (st _ (by omega) (by omega) (by omega))
    (st _ (by omega) (by nlinarith) (by omega))) (Nat.lt_add_of_pos_right (local_pos hd))

#print axioms target_formula
#print axioms target_eq_runner
#print axioms target_strict

end CliqueMinimum.Second
