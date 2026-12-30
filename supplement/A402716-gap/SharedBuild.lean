module

public import GapDefs
import all Optimal

/-!
# A realization by adding one shared leaf
-/

@[expose] public section
namespace CliqueMinimum.Second
open Finset GraphBound
open scoped Classical
noncomputable section
namespace Shared

abbrev Leaf := ℕ × ℕ
abbrev Vertex := ℕ ⊕ Leaf

def rel (x y : Leaf) (i : ℕ) : Prop :=
  y.1 = i ∨ (y = x ∧ i = 1)

def edge (x : Leaf) : Vertex → Vertex → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr y => rel x y i
  | .inr y, .inl i => rel x y i
  | .inr _, .inr _ => False

def graph (x : Leaf) : SimpleGraph Vertex where
  Adj := edge x
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact Ne.symm h
    all_goals exact h⟩
  loopless := ⟨by intro y; cases y <;> simp [edge]⟩

theorem joined (x : Leaf) (A : Finset ℕ) (B : Finset Leaf)
    (ha : A.Nonempty) (hb : ∀ y ∈ B, y.1 ∈ A) :
    Joined (graph x) (A.disjSum B) := by
  have h := CoreLeaf.joined Prod.fst A B ha hb
  refine ⟨h.1, ?_⟩
  intro S hs hn he
  obtain ⟨i, hi, j, hj, e⟩ := h.2 S hs hn he
  refine ⟨i,hi,j,hj,?_⟩
  cases i <;> cases j
  · exact e
  · exact Or.inl e
  · exact Or.inl e
  · exact e

theorem independent (x : Leaf) (A : Finset ℕ) (B : Finset Leaf) :
    Indep (graph x) (A.disjSum B) ↔ A.card ≤ 1 ∧ ∀ y ∈ B, ¬∃ i ∈ A, rel x y i := by
  rw [card_le_one]
  constructor
  · intro h
    refine ⟨fun i hi j hj => not_not.mp
      (h (.inl i) (inl_mem_disjSum.mpr hi) (.inl j) (inl_mem_disjSum.mpr hj)), ?_⟩
    rintro y hy ⟨i,hi,e⟩
    exact h (.inr y) (inr_mem_disjSum.mpr hy) (.inl i) (inl_mem_disjSum.mpr hi) e
  · rintro ⟨hc,hl⟩ a ha b hb
    cases a <;> cases b
    · exact fun e => e (hc _ (inl_mem_disjSum.mp ha) _ (inl_mem_disjSum.mp hb))
    · exact fun e => hl _ (inr_mem_disjSum.mp hb) ⟨_,inl_mem_disjSum.mp ha,e⟩
    · exact fun e => hl _ (inr_mem_disjSum.mp ha) ⟨_,inl_mem_disjSum.mp hb,e⟩
    · exact fun e => e

/-- Once the centers of an independent subset have been fixed, the leaf sum
vanishes unless each available leaf is adjacent to one of those centers. -/
theorem collapse (x : Leaf) (S : Finset ℕ) (T : Finset Leaf) :
    CliqueCoefficients.alt (avoid (graph x)) (S.disjSum T) =
      (if T = ∅ then 1 else 0) -
        ∑ i ∈ S, if ∀ y ∈ T, rel x y i then (1 : ℤ) else 0 := by
  let f (A : Finset ℕ) := if A.card ≤ 1 ∧ ∀ y ∈ T, ∃ i ∈ A, rel x y i
                          then (-1 : ℤ)^A.card else 0
  have reduce : CliqueCoefficients.alt (avoid (graph x)) (S.disjSum T) =
      ∑ A ∈ S.powerset, f A := by
    rw [CliqueCoefficients.alt, CoreLeaf.split_sum]
    refine sum_congr rfl fun A _ => ?_
    simp only [card_disjSum,pow_add,avoid,independent,mul_assoc,← mul_sum]
    by_cases h : A.card ≤ 1
    · simp only [h,true_and,mul_ite,mul_one,mul_zero]
      rw [← sum_filter,CliqueCoefficients.filterPowerset,sum_powerset_neg_one_pow_card]
      simp [filter_eq_empty_iff,f,h]
    · simp [f,h]
  have fs (A : Finset ℕ) :
      f A = (if A = ∅ then f ∅ else 0) + (if A.card = 1 then f A else 0) := by
    by_cases h : A = ∅
    · subst A; simp
    by_cases h' : A.card = 1
    · simp [h,h']
    have he : ¬ A.card ≤ 1 := by
      have := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
      omega
    simp [f,h,h',he]
  have f0 : f ∅ = if T = ∅ then 1 else 0 := by simp [f,eq_empty_iff_forall_notMem]
  have f1 (i : ℕ) : f {i} = -(if ∀ y ∈ T, rel x y i then 1 else 0) := by
    simp [f]
    split <;> simp
  rw [reduce]
  calc
    _ = ∑ A ∈ S.powerset, ((if A = ∅ then f ∅ else 0) +
            (if A.card = 1 then f A else 0)) := sum_congr rfl fun A _ => fs A
    _ = f ∅ + ∑ A ∈ S.powersetCard 1, f A := by
      rw [sum_add_distrib,powersetCard_eq_filter,sum_filter]
      simp
    _ = _ := by
      rw [powersetCard_one,sum_map,f0,sub_eq_add_neg,← sum_neg_distrib]
      exact congrArg (_ + ·) (sum_congr rfl fun i _ => f1 i)

def present (x : Leaf) (S : Finset ℕ) (T : Finset Leaf) : ℕ :=
  if CliqueCoefficients.alt (avoid (graph x)) (S.disjSum T) = 0 then 0 else 1

theorem total (x : Leaf) (A : Finset ℕ) (B : Finset Leaf) :
    W (graph x) (A.disjSum B) =
      ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, present x S T := by
  rw [W,supp,card_eq_sum_ones,sum_filter,CoreLeaf.split_sum]
  simp [coeff,CliqueCoefficients.coef,present]

theorem ordinary {x : Leaf} (S : Finset ℕ) {T : Finset Leaf} (hx : x ∉ T) :
    present x S T = CliqueCoefficients.nz Prod.fst S T := by
  have eq (i : ℕ) : (∀ y ∈ T, rel x y i) ↔ CliqueCoefficients.same Prod.fst T i := by
    constructor
    · intro h y hy
      exact (h y hy).resolve_right (fun e => hx (e.1 ▸ hy))
    · exact fun h y hy => .inl (h y hy)
  simp only [present,collapse,CliqueCoefficients.nz,CliqueCoefficients.coefficient,
    CliqueCoefficients.collapse,eq]
  simp

def hit (i : ℕ) := i = 0 ∨ i = 1

/-- In a subset containing the shared leaf, only its two incident centers contribute. -/
theorem extra {q : ℕ} (S : Finset ℕ) {T : Finset Leaf} (hx : (0,q) ∉ T) :
    CliqueCoefficients.alt (avoid (graph (0,q))) (S.disjSum (insert (0,q) T)) =
      - ∑ i ∈ S.filter hit, if CliqueCoefficients.same Prod.fst T i then (1 : ℤ) else 0 := by
  rw [collapse,ite_eq_right (insert_ne_empty _ _),zero_sub,sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : (∀ y ∈ insert (0,q) T, rel (0,q) y i) ↔
      hit i ∧ CliqueCoefficients.same Prod.fst T i := by
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · rcases h _ (mem_insert_self _ _) with ha | ha
        · exact .inl ha.symm
        · exact .inr ha.2
      · intro y hy
        exact (h y (mem_insert_of_mem hy)).resolve_right (fun e => hx (e.1 ▸ hy))
    · rintro ⟨h,h'⟩ y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact h.elim (fun e => .inl e.symm) (fun e => .inr ⟨rfl,e⟩)
      · exact .inl (h' y hy)
  by_cases h : hit i <;> simp only [he,h,true_and,false_and,ite_true,ite_false]

theorem extra_nonempty {q : ℕ} (S : Finset ℕ) {T : Finset Leaf}
    (hx : (0,q) ∉ T) (ht : T ≠ ∅) :
    present (0,q) S (insert (0,q) T) = CliqueCoefficients.nz Prod.fst (S.filter hit) T := by
  rw [present,extra S hx,CliqueCoefficients.nz,CliqueCoefficients.coefficient,
    CliqueCoefficients.collapse,ite_eq_right ht,zero_sub]
  simp

theorem extra_empty (q : ℕ) (S : Finset ℕ) :
    present (0,q) S (insert (0,q) ∅) = if S.filter hit = ∅ then 0 else 1 := by
  rw [present,extra S (notMem_empty _)]
  simp [CliqueCoefficients.same]

theorem extra_row {q : ℕ} (S : Finset ℕ) {B : Finset Leaf} (hx : (0,q) ∉ B) :
    (∑ T ∈ B.powerset, present (0,q) S (insert (0,q) T)) =
      (if S.filter hit = ∅ then 0 else 1) +
      ∑ i ∈ S.filter hit, (2 ^ (CliqueCoefficients.fiber Prod.fst B i).card - 1) := by
  rw [← sum_erase_add _ _ (show ∅ ∈ B.powerset by simp),extra_empty,add_comm]
  congr 1
  calc
    _ = ∑ T ∈ B.powerset.erase ∅, ∑ i ∈ S.filter hit,
        if CliqueCoefficients.same Prod.fst T i then 1 else 0 := by
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨ht,hs⟩ := mem_erase.mp hT
      rw [extra_nonempty S (notMem_mono (mem_powerset.mp hs) hx) ht,
        CliqueCoefficients.nz_leaf _ _ _ ht]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => CliqueCoefficients.leafCount Prod.fst B i

theorem hit_eq {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) :
    A.filter hit = {0,1} := by
  ext i
  simp only [mem_filter,hit,mem_insert,mem_singleton]
  exact and_iff_right_of_imp (by rintro (rfl|rfl) <;> assumption)

/-- When there are no other leaves, the two centers may contribute to the same
monomial. Count subsets hitting their pair once, even if they contain both. -/
theorem hit_count {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) :
    (∑ S ∈ A.powerset, if S.filter hit = ∅ then 0 else (1 : ℕ)) =
    2 ^ A.card - 2 ^ (A.card - 2) := by
  have he : (A.powerset.filter fun S => S.filter hit = ∅) =
      (A.filter fun i => ¬ hit i).powerset := by
    rw [← CliqueCoefficients.filterPowerset]
    ext S
    simp [filter_eq_empty_iff]
  have hc : (A.filter fun i => ¬ hit i).card = A.card - 2 := by
    have h := card_filter_add_card_filter_not (s := A) hit
    rw [hit_eq h0 h1] at h
    simp at h
    omega
  have h := card_filter_add_card_filter_not (s := A.powerset) (fun S => S.filter hit = ∅)
  rw [he,card_powerset,hc,card_powerset] at h
  have hb := sum_boole (R := ℕ) (fun S : Finset ℕ => ¬ S.filter hit = ∅) A.powerset
  simp only [ite_not,Nat.cast_id] at hb
  rw [hb]
  omega

theorem extra_total {q : ℕ} {A : Finset ℕ} {B : Finset Leaf} (hx : (0,q) ∉ B)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hf0 : (CliqueCoefficients.fiber Prod.fst B 0).card = q)
    (hf1 : (CliqueCoefficients.fiber Prod.fst B 1).card = q) :
    (∑ S ∈ A.powerset, ∑ T ∈ B.powerset, present (0,q) S (insert (0,q) T)) =
      (2^A.card - 2^(A.card-2)) + 2^(A.card-1)*(2*(2^q-1)) := by
  simp_rw [extra_row _ hx]
  rw [sum_add_distrib,hit_count h0 h1]
  simp_rw [sum_filter]
  rw [CliqueCoefficients.sum_subsets, ← sum_filter,hit_eq h0 h1]
  simp [hf0,hf1,two_mul]

theorem joined_count {q : ℕ} {A : Finset ℕ} {B : Finset Leaf} (hx : (0,q) ∉ B)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hf0 : (CliqueCoefficients.fiber Prod.fst B 0).card = q)
    (hf1 : (CliqueCoefficients.fiber Prod.fst B 1).card = q) :
    terms (graph (0,q)) (A.disjSum (insert (0,q) B)) =
      CliqueCoefficients.terms Prod.fst A B +
        ((2^A.card - 2^(A.card-2)) + 2^(A.card-1)*(2*(2^q-1))) := by
  have he (S : Finset ℕ) : (∑ T ∈ B.powerset, present (0,q) S T) =
      ∑ T ∈ B.powerset, CliqueCoefficients.nz Prod.fst S T :=
    sum_congr rfl fun _ ht => ordinary S (notMem_mono (mem_powerset.mp ht) hx)
  have hw := terms_succ (graph (0,q)) (A.disjSum (insert (0,q) B))
  rw [total] at hw
  simp_rw [sum_powerset_insert hx,he] at hw
  rw [sum_add_distrib,extra_total hx h0 h1 hf0 hf1] at hw
  have hc := CliqueCoefficients.plus_constant Prod.fst A B
  unfold CliqueCoefficients.weight at hc
  rw [← hc] at hw
  omega

/-- Group sizes before inserting the additional shared leaf (0,q). -/
def sizes (d q : ℕ) := q :: q :: List.replicate (d-2) (q+1)

theorem length_sizes {d q : ℕ} (hd : 4 ≤ d) : (sizes d q).length = d := by
  simp [sizes]
  omega

theorem sum_sizes {d q : ℕ} (hd : 4 ≤ d) : (sizes d q).sum + 1 = d*q+(d-1) := by
  simp [sizes,List.sum_replicate]
  have hs : (d-2)+2 = d := by omega
  have hr : d-1 = d-2+1 := by omega
  nlinarith [congrArg (· * q) hs]

theorem choices {d q : ℕ} (hd : 4 ≤ d) :
    d + CoverBalance.leafChoices (sizes d q) + 2^q = (d + (d-1))*2^q := by
  have h := CoverBalance.splitCost (sizes d q)
  rw [length_sizes hd] at h
  rw [← h]
  simp [CoverBalance.cost,sizes,List.sum_replicate,pow_succ]
  have hs : (d-2)+2 = d := by omega
  have hr : d-1 = d-2+1 := by omega
  nlinarith [congrArg (· * 2^q) hs,congrArg (· * 2^q) hr]

theorem base_cost {n d q : ℕ} (hd : 4 ≤ d) (hn : n = d + d*q + (d-1)) :
    CoverBalance.terms (sizes d q) + 2^(d-1)*2^q = cost n d := by
  have hs := CliqueMinimum.spec hn (by omega)
  rw [← choices (q:=q) hd] at hs
  rw [CoverBalance.terms,length_sizes hd]
  have hv : 2^d - d - 1 + d + 1 = 2^d := by
    have : d < 2^d := Nat.lt_two_pow_self
    omega
  nlinarith

theorem price {n d q : ℕ} (hd : 4 ≤ d) (hn : n = d + d*q + (d-1)) :
    CoverBalance.terms (sizes d q) +
       ((2^d - 2^(d-2)) + 2^(d-1)*(2*(2^q-1))) =
      cost n d + 2^(d-2)*(2^(q+1)-1) := by
  have hd1 : 2^(d-1) = 2^(d-2)*2 := by rw [← pow_succ,show d-2+1=d-1 by omega]
  have hd2 : 2^d - 2^(d-2) = 2^(d-2)*3 := by
    have : 2^d = 2^(d-1)*2 := by rw [← pow_succ,show d-1+1=d by omega]
    omega
  have hq : 2^q = (2^q-1)+1 := by have := Nat.two_pow_pos q; omega
  have hq' : 2^(q+1)-1 = 2*(2^q-1)+1 := by rw [pow_succ]; omega
  rw [← base_cost hd hn,hd1,hd2,hq']
  nth_rw 2 [hq]
  ring

end Shared

open Shared CliqueBridge in
/-- A clique with two groups of q private leaves and one common leaf realizes the gap. -/
theorem shared_build {n d q : ℕ} (hd : 4 ≤ d) (hq : 3 ≤ q) (hn : n = d + d*q + (d-1)) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧
      GraphBound.OEIS.monomials G = cost n d + 2^(d-2)*(2^(q+1)-1) := by
  have _ := hq  -- This construction actually works for all q.
  let ys := sizes d q
  let A := centers ys
  let B := leaves ys
  have hl : ys.length = d := length_sizes hd
  have ha : A.card = d := by simp [A,centers,hl]
  have h0 : 0 ∈ A := by simp [A,centers,hl]; omega
  have h1 : 1 ∈ A := by simp [A,centers,hl]; omega
  have hf0 : (CliqueCoefficients.fiber Prod.fst B 0).card = q := by
    rw [fiber_eq h0,card_family]
    rfl
  have hf1 : (CliqueCoefficients.fiber Prod.fst B 1).card = q := by
    rw [fiber_eq h1,card_family]
    rfl
  have hx : (0,q) ∉ B := by
    intro h
    have hf : (0,q) ∈ CliqueCoefficients.fiber Prod.fst B 0 := mem_filter.mpr ⟨h,rfl⟩
    rw [fiber_eq h0] at hf
    simp [family,sizeAt,ys,sizes] at hf
  have hc : (A.disjSum (insert (0,q) B)).card = n := by
    rw [card_disjSum,ha,card_insert_of_notMem hx,card_leaves]
    have hs : ys.sum + 1 = d*q+(d-1) := Shared.sum_sizes hd
    omega
  have hj : Joined (graph (0,q)) (A.disjSum (insert (0,q) B)) := by
    refine joined _ _ _ ⟨0,h0⟩ ?_
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact h0
    · exact owner_exists hy
  obtain ⟨G,hG,hv⟩ := relabel (graph (0,q)) hc hj
  refine ⟨G,(joined_univ G).mp hG,?_⟩
  rw [GraphBound.OEIS.monomials_eq,hv,joined_count hx h0 h1 hf0 hf1,ha]
  have hb := bridge ys
  unfold actual at hb
  rw [hb]
  exact price hd hn

#print axioms shared_build

end
end CliqueMinimum.Second
