module

public import OEIS

/-!
# Uniqueness of a balanced clique with leaves

We use the graph notation of Po-Han Shih's OEIS A402716 formalization.
The argument matches centers by their number of leaves, then chooses
a bijection independently between each matched pair of leaf sets.
-/

@[expose] public section
namespace CliqueMinimum
open GraphBound Finset
open scoped Classical

/-- A clique of d centers, each with q or q+1 private leaves. -/
def Shape {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (d q : ℕ) : Prop :=
  univ = A ∪ B ∧ Disjoint A B ∧ A.card = d ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j) ∧ Indep G B ∧
  (∀ y ∈ B, ∃! i, i ∈ A ∧ G.Adj i y) ∧
  (∀ i ∈ A, (side G B i).card = q ∨ (side G B i).card = q+1)

variable {n d q : ℕ} {G H : SimpleGraph (Fin n)} {A B C D : Finset (Fin n)}

/-- The order determines how many centers have the larger leaf count. -/
private theorem shape_order (h : Shape G A B d q) :
    n = d + (d*q + Fintype.card {i : ↥A // (side G B i).card = q+1}) := by
  obtain ⟨hu, hd, ha, _, _, hp, hs⟩ := h
  have hpart : B = A.biUnion (side G B) := by
    ext y
    rw [mem_biUnion]
    constructor
    · intro hy
      obtain ⟨i, ⟨hi, hadj⟩, _⟩ := hp y hy
      exact ⟨i, hi, mem_side.mpr ⟨hy, hadj⟩⟩
    · rintro ⟨_, _, hy⟩
      exact (mem_side.mp hy).1
  have hdis : (A : Set (Fin n)).PairwiseDisjoint (side G B) := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun y hy hz => hne ?_
    exact (hp y (mem_side.mp hy).1).unique ⟨hi, (mem_side.mp hy).2⟩ ⟨hj, (mem_side.mp hz).2⟩
  calc
    n = A.card + B.card := by
      have hcard := congrArg Finset.card hu
      rwa [card_univ, Fintype.card_fin, card_union_of_disjoint hd] at hcard
    _ = d + ∑ i : ↥A, (side G B i).card := by
      rw [ha]
      refine congrArg (d + ·) ?_
      exact ((congrArg Finset.card hpart).trans (card_biUnion hdis)).trans
        (sum_attach A (fun i => (side G B i).card)).symm
    _ = d + ∑ i : ↥A, (q + if (side G B i).card = q+1 then 1 else 0) := by
      refine congrArg (d + ·) (sum_congr rfl fun i _ => ?_)
      have hq := hs i i.property
      split <;> omega
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, ha,
        smul_eq_mul, sum_boole, Nat.cast_id, Fintype.card_subtype]

private theorem match_centers (h : Shape G A B d q) (h' : Shape H C D d q) :
    ∃ e : ↥A ≃ ↥C, ∀ i : ↥A, (side G B i).card = (side H D (e i)).card := by
  let P := fun i : ↥A => (side G B i).card = q+1
  let Q := fun j : ↥C => (side H D j).card = q+1
  have hlarge : Fintype.card {i // P i} = Fintype.card {j // Q j} :=
    Nat.add_left_cancel (Nat.add_left_cancel ((shape_order h).symm.trans (shape_order h')))
  have hsmall : Fintype.card {i // ¬P i} = Fintype.card {j // ¬Q j} := by
    rw [Fintype.card_subtype_compl P, Fintype.card_subtype_compl Q,
      Fintype.card_coe, Fintype.card_coe, h.2.2.1, h'.2.2.1, hlarge]
  let a := Fintype.equivOfCardEq hlarge
  let b := Fintype.equivOfCardEq hsmall
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl Q))
  refine ⟨e, fun i => ?_⟩
  have hp : P i ↔ Q (e i) := by
    by_cases hi : P i
    · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]
      exact iff_of_true hi (a ⟨i,hi⟩).property
    · simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi]
      exact iff_of_false hi (b ⟨i,hi⟩).property
  have h1 := h.2.2.2.2.2.2 i i.property
  have h2 := h'.2.2.2.2.2.2 (e i) (e i).property
  dsimp only [P,Q] at hp
  omega

/-- Coordinates consist of a center or a leaf labeled by its unique center. -/
private abbrev Places (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :=
  ↥A ⊕ (Σ i : ↥A, ↥(side G B i))

private def locate : Places G A B → Fin n
  | .inl i => i.val
  | .inr p => p.2.val

private theorem locate_bijective (h : Shape G A B d q) :
    Function.Bijective (locate (G := G) (A := A) (B := B)) := by
  obtain ⟨hu, hd, _, _, _, hp, _⟩ := h
  constructor
  · rintro (i | ⟨i,y⟩) (j | ⟨j,z⟩) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · change i.val = z.val at heq
      exact (disjoint_left.mp hd i.property (heq.symm ▸ (mem_side.mp z.property).1)).elim
    · change y.val = j.val at heq
      exact (disjoint_left.mp hd j.property (heq ▸ (mem_side.mp y.property).1)).elim
    · change y.val = z.val at heq
      obtain ⟨hy, hiy⟩ := mem_side.mp y.property
      have hjy : G.Adj j y := heq.symm ▸ (mem_side.mp z.property).2
      have hij : i = j := Subtype.ext ((hp y hy).unique ⟨i.property,hiy⟩ ⟨j.property,hjy⟩)
      subst j
      have : y = z := Subtype.ext heq
      subst z
      rfl
  · intro x
    have hx : x ∈ A ∪ B := hu ▸ mem_univ x
    rcases mem_union.mp hx with hA | hB
    · exact ⟨.inl ⟨x,hA⟩, rfl⟩
    · obtain ⟨i, ⟨hi, hix⟩, _⟩ := hp x hB
      exact ⟨.inr ⟨⟨i,hi⟩, ⟨x, mem_side.mpr ⟨hB,hix⟩⟩⟩, rfl⟩

private theorem center_adj (h : Shape G A B d q) (i j : ↥A) :
    G.Adj i.val j.val ↔ i ≠ j := by
  refine ⟨fun he hij => he.ne (congrArg Subtype.val hij), fun hij => ?_⟩
  exact h.2.2.2.1 i i.property j j.property (fun he => hij (Subtype.ext he))

private theorem leaf_adj (h : Shape G A B d q) (i j : ↥A) (y : ↥(side G B j)) :
    G.Adj i.val y.val ↔ i = j := by
  obtain ⟨hy,hjy⟩ := mem_side.mp y.property
  refine ⟨fun hiy => ?_, fun he => he.symm ▸ hjy⟩
  exact Subtype.ext ((h.2.2.2.2.2.1 y hy).unique ⟨i.property,hiy⟩ ⟨j.property,hjy⟩)

private theorem leaves_indep (h : Shape G A B d q) {i j : ↥A}
    (y : ↥(side G B i)) (z : ↥(side G B j)) : ¬G.Adj y.val z.val :=
  h.2.2.2.2.1 y (mem_side.mp y.property).1 z (mem_side.mp z.property).1

/-- The two balanced distributions differ only by independent choices of names
for each group of centers and for the leaves attached to each center. -/
theorem shape_iso (h : Shape G A B d q) (h' : Shape H C D d q) : Nonempty (G ≃g H) := by
  obtain ⟨e, he⟩ := match_centers h h'
  let l : ∀ i : ↥A, ↥(side G B i) ≃ ↥(side H D (e i)) :=
    fun i => Finset.equivOfCardEq (he i)
  let m : Places G A B ≃ Places H C D := Equiv.sumCongr e (Equiv.sigmaCongr e l)
  let g : Places G A B ≃ Fin n := Equiv.ofBijective _ (locate_bijective h)
  let k : Places H C D ≃ Fin n := Equiv.ofBijective _ (locate_bijective h')
  let f := g.symm.trans (m.trans k)
  refine ⟨{toEquiv := f, map_rel_iff' := ?_}⟩
  intro x y
  obtain ⟨a, rfl⟩ := g.surjective x
  obtain ⟨b, rfl⟩ := g.surjective y
  simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases a with i | ⟨i,u⟩ <;> rcases b with j | ⟨j,v⟩
  · change H.Adj (e i).val (e j).val ↔ G.Adj i.val j.val
    rw [center_adj h', center_adj h, ne_eq, e.injective.eq_iff]
  · change H.Adj (e i).val (l j v).val ↔ G.Adj i.val v.val
    rw [leaf_adj h' (e i) (e j), leaf_adj h i j, e.injective.eq_iff]
  · change H.Adj (l i u).val (e j).val ↔ G.Adj u.val j.val
    rw [H.adj_comm, G.adj_comm, leaf_adj h' (e j) (e i), leaf_adj h j i, e.injective.eq_iff]
  · exact iff_of_false (leaves_indep h' (l i u) (l j v)) (leaves_indep h u v)

end CliqueMinimum
end
