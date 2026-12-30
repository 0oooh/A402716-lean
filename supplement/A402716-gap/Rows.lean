module

public import GapDefs
public import Mathlib.Data.Finset.Interval
import all Clique

/-!
# Quantitative surplus for missing edges and shared neighbors

The product and covering arguments refine Po-Han Shih's `CoreCharge.lean`
(© 2026 Po-Han Shih, <https://creativecommons.org/licenses/by/4.0/>).
Source: <https://github.com/stantheman0128/A402716-minimum-support/blob/2aa27a2c12563542f586da428a8c91a7902968d0/CoreCharge.lean>.
We keep the unused choices in each row and sum the resulting improvements
over all rows containing a prescribed pair, or meeting that pair.
-/

@[expose] public section
namespace CliqueMinimum.Second
open GraphBound Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B T : Finset (Fin n)}

private def row (G : SimpleGraph (Fin n)) (B T : Finset (Fin n)) :=
  B.powerset.filter fun Y => coeff G (T ∪ Y) ≠ 0

private def maximalSets (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :=
  T.powerset.filter fun M => M.Nonempty ∧ MaximalInd G T M

private theorem mem_maximalSets {M : Finset (Fin n)} :
    M ∈ maximalSets G T ↔ M.Nonempty ∧ MaximalInd G T M :=
  ⟨fun hM => (mem_filter.mp hM).2,
   fun hM => mem_filter.mpr ⟨mem_powerset.mpr hM.2.sub, hM⟩⟩

private theorem sum_bonus (hd : Disjoint A B) (bonus : Finset (Fin n) → ℕ)
    (hrow : ∀ T ⊆ A, (if T.card = 1 then 0 else 1) + (∑ i ∈ T, charge G A B i) +
      bonus T ≤ (row G B T).card) :
    2^A.card - A.card + 2^(A.card-1) * (∑ i ∈ A, charge G A B i) +
      (∑ T ∈ A.powerset, bonus T) ≤ W G (A ∪ B) := by
  have hsum := card_eq_sum_card_fiberwise (s := supp G (A ∪ B)) (t := A.powerset)
    (f := fun S => S ∩ A) (fun _ _ => mem_powerset.mpr inter_subset_right)
  rw [W, hsum, ← CliqueCoefficients.pure_count A,
    ← CliqueCoefficients.sum_subsets A (charge G A B), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T ht => ?_
  exact (hrow T (mem_powerset.mp ht)).trans (row_in_fiber hd (mem_powerset.mp ht))

private def spare (e : ℕ) (M : Finset (Fin n)) := if 2 ≤ M.card then e else 0

private theorem spare_product (u : Fin n → ℕ) (M : Finset (Fin n)) {r e : ℕ}
    (hu : ∀ i ∈ M, r ≤ u i)
    (pair : ∀ a b : ℕ, r ≤ a → r ≤ b → a + b + e ≤ a*b) :
    (∑ i ∈ M, u i) + spare e M ≤ ∏ i ∈ M, u i := by
  induction M using Finset.induction_on with
  | empty => simp [spare]
  | @insert i M hi ih =>
    have h3 := hu i (mem_insert_self i M)
    have hrest : ∀ j ∈ M, r ≤ u j := fun j hj => hu j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, spare, card_insert_of_notMem hi]
    rcases M.eq_empty_or_nonempty with hm|hm
    · subst M
      simp
    · obtain ⟨j, hj⟩ := hm
      have hsum : r ≤ ∑ j ∈ M, u j :=
        le_trans (hrest j hj) (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hj)
      have hle : ∑ j ∈ M, u j ≤ ∏ j ∈ M, u j := by
        have h := ih hrest
        omega
      refine le_trans ?_ (Nat.mul_le_mul_left _ hle)
      have h := pair _ _ h3 hsum
      split <;> omega

private theorem spare_choices {M : Finset (Fin n)} {q e : ℕ} (hm : M ⊆ A)
    (hp : ∀ i ∈ A, q ≤ (priv G A B i).card)
    (pair : ∀ a b : ℕ, 2^q-1 ≤ a → 2^q-1 ≤ b → a+b+e ≤ a*b) :
    (∑ i ∈ M, charge G A B i) + spare e M ≤ (coreFamily G A B M).card := by
  let u := fun i => 2^(priv G A B i).card - 1
  have hu : ∀ i ∈ M, 2^q - 1 ≤ u i := fun i hi =>
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (hp i (hm hi))) 1
  refine le_trans ?_ (coreFamily_card hm)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (spare_product u M hu pair))
  rw [Nat.add_mul, sum_mul]
  exact Nat.add_le_add
    (sum_le_sum fun _ hi =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (sharedPool_bound hm hi)))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private def unused (G : SimpleGraph (Fin n)) (A B T : Finset (Fin n)) :=
  row G B T \ (maximalSets G T).biUnion (coreFamily G A B)

/-- Keep the unused support choices and the product surplus separately. -/
private theorem row_budget {q e : ℕ} (hd : Disjoint A B) (hi : Indep G B)
    (hp : ∀ i ∈ A, q ≤ (priv G A B i).card) (ht : T ⊆ A)
    (pair : ∀ a b : ℕ, 2^q-1 ≤ a → 2^q-1 ≤ b → a+b+e ≤ a*b) :
    (∑ i ∈ T, charge G A B i) + (∑ M ∈ maximalSets G T, spare e M) +
      (unused G A B T).card ≤ (row G B T).card := by
  let F := maximalSets G T
  have hs : ∀ M ∈ F, M ⊆ T := fun _ hM => (mem_maximalSets.mp hM).2.sub
  have ha : ∀ M ∈ F, M ⊆ A := fun M hM => Subset.trans (hs M hM) ht
  have hc : ∀ i ∈ T, ∃ M ∈ F, i ∈ M := by
    intro i hI
    have hx : Indep G {i} := by
      intro x hx y hy
      rw [mem_singleton] at hx hy
      exact fun edge => edge.ne (hx.trans hy.symm)
    obtain ⟨M, hM, hmax⟩ := hx.extend_maximal (singleton_subset_iff.mpr hI)
    have hmem := singleton_subset_iff.mp hM
    exact ⟨M, mem_maximalSets.mpr ⟨⟨i, hmem⟩, hmax⟩, hmem⟩
  have hdis : (↑F : Set (Finset (Fin n))).PairwiseDisjoint (coreFamily G A B) :=
    fun M hM N hN hne => coreFamily_disjoint (ha M hM) (ha N hN) hne
  have hsub : F.biUnion (coreFamily G A B) ⊆ row G B T := by
    intro Y hY
    obtain ⟨M, hM, hy⟩ := mem_biUnion.mp hY
    obtain ⟨hys, hne⟩ := coreFamily_support hd hi ht (mem_maximalSets.mp hM).2 hy
    exact mem_filter.mpr ⟨mem_powerset.mpr hys, hne⟩
  have hsum := sum_le_sum (s := F) fun M hM => spare_choices (ha M hM) hp pair
  rw [sum_add_distrib, ← card_biUnion hdis] at hsum
  have hcover := CoreCharge.cover (charge G A B) T F hs hc
  have heq : (unused G A B T).card = (row G B T).card -
      (F.biUnion (coreFamily G A B)).card := card_sdiff_of_subset hsub
  have hle := card_le_card hsub
  change (∑ i ∈ T, charge G A B i) + (∑ M ∈ F, spare e M) +
      (unused G A B T).card ≤ (row G B T).card
  omega

private theorem pair_budget {q e : ℕ} (hd : Disjoint A B) (hi : Indep G B)
    (hp : ∀ i ∈ A, q ≤ (priv G A B i).card) (ht : T ⊆ A)
    (pair : ∀ a b : ℕ, 2^q-1 ≤ a → 2^q-1 ≤ b → a+b+e ≤ a*b)
    {i j : Fin n} (it : i ∈ T) (jt : j ∈ T) (ne : i ≠ j) (miss : ¬G.Adj i j) :
    (∑ i ∈ T, charge G A B i) + e ≤ (row G B T).card := by
  have hind : Indep G {i,j} := by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact hxy.ne rfl
    · exact miss hxy
    · exact miss hxy.symm
    · exact hxy.ne rfl
  have hsub : ({i,j} : Finset (Fin n)) ⊆ T := insert_subset it (singleton_subset_iff.mpr jt)
  obtain ⟨M, hM, hmax⟩ := hind.extend_maximal hsub
  have h2 := card_le_card hM
  rw [card_pair_eq_two_iff.mpr ne] at h2
  have hmem : M ∈ maximalSets G T := mem_maximalSets.mpr ⟨card_pos.mp (by omega), hmax⟩
  have hspare := single_le_sum (f := spare e) (fun _ _ => Nat.zero_le _) hmem
  rw [spare, ite_eq_left h2] at hspare
  have h := row_budget hd hi hp ht pair
  omega

/-- In a clique row, every independent set covering a singleton is itself a
singleton. At least one contributes, and all have the same sign. -/
private theorem clique_singleton {y : Fin n} (hd : Disjoint T {y})
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j) (hn : ∃ i ∈ T, G.Adj i y) :
    coeff G (T ∪ {y}) ≠ 0 := by
  have one (x : Fin n) : Indep G {x} := by
    intro i hi j hj e
    exact e.ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)
  rw [signedCover hd (one y)]
  refine mul_ne_zero (pow_ne_zero _ (by decide)) (ne_of_lt ?_)
  refine lt_of_lt_of_eq ?_ (sum_const_zero (s := T.powerset) (M := ℤ))
  obtain ⟨i, hi, iy⟩ := hn
  refine sum_lt_sum ?_ ⟨{i}, mem_powerset.mpr (singleton_subset_iff.mpr hi), ?_⟩
  · intro D hD
    split
    · rename_i good
      have sub := mem_powerset.mp hD
      have hle : D.card ≤ 1 := by
        refine card_le_one.mpr fun a ha b hb => ?_
        by_contra hab
        exact good.1 a ha b hb (hc a (sub ha) b (sub hb) hab)
      obtain ⟨_, a, ha, _⟩ := mem_hood.mp (good.2 (mem_singleton_self y))
      have hp := card_pos.mpr (show D.Nonempty from ⟨a,ha⟩)
      rw [show D.card = 1 by omega]
      decide
    · exact le_rfl
  · have cov : ({y} : Finset (Fin n)) ⊆ hood G {y} {i} :=
      singleton_subset_iff.mpr (mem_hood.mpr ⟨mem_singleton_self y, i, mem_singleton_self i, iy.symm⟩)
    rw [ite_eq_left ⟨one i, cov⟩, card_singleton]
    decide

private theorem unused_count (hd : Disjoint A B) (ht : T ⊆ A)
    (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j)
    {y : Fin n} (yb : y ∈ B) (hn : ∃ i ∈ T, G.Adj i y) (hbad : ∀ k, y ∉ priv G A B k) :
    (if T.card = 1 then 0 else 1) + 1 ≤ (unused G A B T).card := by
  have ys := singleton_subset_iff.mpr yb
  have mem : ({y} : Finset (Fin n)) ∈ unused G A B T := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ys,
      clique_singleton ((hd.mono_left ht).mono_right ys) hc hn⟩, ?_⟩
    intro hy
    obtain ⟨M, hM, h⟩ := mem_biUnion.mp hy
    obtain ⟨k, hk⟩ := (mem_maximalSets.mp hM).1
    obtain ⟨z, hz, hpriv⟩ := (mem_coreFamily.mp h).2 k hk
    exact hbad k (mem_singleton.mp hz ▸ hpriv)
  by_cases h1 : T.card = 1
  · rw [ite_eq_left h1]
    exact card_pos.mpr ⟨_,mem⟩
  rw [ite_eq_right h1]
  have empty : (∅ : Finset (Fin n)) ∈ unused G A B T := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩, ?_⟩
    · rw [union_empty]
      exact pureClique hc h1
    · intro he
      obtain ⟨M,hM,h⟩ := mem_biUnion.mp he
      exact (coreFamily_nonempty (mem_maximalSets.mp hM).1 h).ne_empty rfl
  have h := card_le_card (insert_subset mem (singleton_subset_iff.mpr empty))
  rwa [card_pair_eq_two_iff.mpr (singleton_ne_empty _)] at h

private theorem hit_count {i j : Fin n} (iA : i ∈ A) (jA : j ∈ A) (ne : i ≠ j)
    (ha : 4 ≤ A.card) :
    (∑ T ∈ A.powerset, if i ∈ T ∨ j ∈ T then 1 else 0) = 3*2^(A.card-2) := by
  have hs : ({i,j} : Finset (Fin n)) ⊆ A :=
    insert_subset iA (singleton_subset_iff.mpr jA)
  have he : (A.powerset.filter fun T => ¬ (i ∈ T ∨ j ∈ T)) = (A \ {i,j}).powerset := by
    ext T
    rw [mem_filter, mem_powerset, mem_powerset]
    constructor
    · rintro ⟨sub, neg⟩ a ha
      refine mem_sdiff.mpr ⟨sub ha, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl|rfl)
      · exact neg (.inl ha)
      · exact neg (.inr ha)
    · intro sub
      refine ⟨Subset.trans sub sdiff_subset, ?_⟩
      rintro (hi|hj)
      · exact (mem_sdiff.mp (sub hi)).2 (by simp)
      · exact (mem_sdiff.mp (sub hj)).2 (by simp)
  have h := card_filter_add_card_filter_not (s := A.powerset) (fun T => i ∈ T ∨ j ∈ T)
  rw [he, card_powerset, card_powerset, card_sdiff_of_subset hs, card_pair_eq_two_iff.mpr ne] at h
  have four : 2^A.card = 2^(A.card-2)*4 := by
    calc
      _ = 2^(A.card-2+2) := by rw [Nat.sub_add_cancel (show 2 ≤ A.card by omega)]
      _ = _ := pow_add _ _ _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  omega

/-- Any shared neighbor gives a further supported choice in each row meeting
the specified pair. For a nonclique row the product surplus alone suffices. -/
theorem shared_rows (hd : Disjoint A B) (hi : Indep G B)
    (hp : ∀ i ∈ A, 2 ≤ (priv G A B i).card) (ha : 4 ≤ A.card)
    {i j y : Fin n} (iA : i ∈ A) (jA : j ∈ A) (ne : i ≠ j) (yb : y ∈ B)
    (iy : G.Adj i y) (jy : G.Adj j y) :
    2^A.card - A.card + 2^(A.card-1) * (∑ i ∈ A, charge G A B i) +
      3*2^(A.card-2) ≤ W G (A ∪ B) := by
  rw [← hit_count iA jA ne ha]
  refine sum_bonus hd _ ?_
  have bad : ∀ k, y ∉ priv G A B k := by
    intro k h
    have unique := (mem_priv.mp h).2
    exact ne ((unique i iA iy).trans (unique j jA jy).symm)
  have pair : ∀ a b : ℕ, 2^2-1 ≤ a → 2^2-1 ≤ b → a+b+3 ≤ a*b :=
    fun _ _ ha hb => CoreCharge.pair ha hb
  intro T ht
  by_cases hit : i ∈ T ∨ j ∈ T
  · rw [ite_eq_left hit]
    by_cases hc : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b
    · have hn : ∃ a ∈ T, G.Adj a y := hit.elim (fun h => ⟨i,h,iy⟩) (fun h => ⟨j,h,jy⟩)
      have h := unused_count hd ht hc yb hn bad
      have h' := row_budget hd hi hp ht pair
      omega
    · push Not at hc
      obtain ⟨a, hat, b, hbt, hab, miss⟩ := hc
      have h := pair_budget hd hi hp ht pair hat hbt hab miss
      split <;> omega
  · rw [ite_eq_right hit, Nat.add_zero]
    exact coreRow hd hi hp ht

#print axioms shared_rows

private theorem both_count {i j : Fin n} (iA : i ∈ A) (jA : j ∈ A) (ne : i ≠ j)
    (ha : 4 ≤ A.card) (q : ℕ) :
    (∑ T ∈ A.powerset, if i ∈ T ∧ j ∈ T then 2*2^q else 0) =
      2^(A.card-1)*2^q := by
  have hs : ({i,j} : Finset (Fin n)) ⊆ A :=
    insert_subset iA (singleton_subset_iff.mpr jA)
  have he : (A.powerset.filter fun T => i ∈ T ∧ j ∈ T) = Icc {i,j} A := by
    ext T
    rw [mem_filter, mem_powerset, mem_Icc]
    rw [insert_subset_iff, singleton_subset_iff, and_comm]
  rw [← sum_filter, sum_const, smul_eq_mul, he, card_Icc_finset hs,
    card_pair_eq_two_iff.mpr ne, ← mul_assoc, ← pow_succ,
    show A.card-2+1 = A.card-1 by omega]

private theorem strong_pair {q : ℕ} (hq : 3 ≤ q) (a b : ℕ)
    (ha : 2^q-1 ≤ a) (hb : 2^q-1 ≤ b) : a+b+(2*2^q+1) ≤ a*b := by
  have hq' : 2^3 ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
  have h := Nat.mul_le_mul_left (a-1) (show 7 ≤ b by omega)
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at h
  omega

/-- A missing edge gives an independent pair in every row containing its
endpoints. Each such row contributes at least twice the private power beyond
the baseline row count. -/
theorem missing_rows (hd : Disjoint A B) (hi : Indep G B) {q : ℕ} (hq : 3 ≤ q)
    (hp : ∀ i ∈ A, q ≤ (priv G A B i).card) (ha : 4 ≤ A.card)
    {i j : Fin n} (iA : i ∈ A) (jA : j ∈ A) (ne : i ≠ j) (miss : ¬G.Adj i j) :
    2^A.card - A.card + 2^(A.card-1) * (∑ i ∈ A, charge G A B i) +
      2^(A.card-1)*2^q ≤ W G (A ∪ B) := by
  rw [← both_count iA jA ne ha q]
  refine sum_bonus hd _ ?_
  intro T ht
  by_cases hit : i ∈ T ∧ j ∈ T
  · rw [ite_eq_left hit]
    have h := pair_budget hd hi hp ht (strong_pair hq) hit.1 hit.2 ne miss
    split <;> omega
  · rw [ite_eq_right hit, Nat.add_zero]
    exact coreRow hd hi (fun i hi => (show 2 ≤ q by omega).trans (hp i hi)) ht

#print axioms missing_rows


end
end CliqueMinimum.Second
