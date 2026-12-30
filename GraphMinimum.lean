module

public import Optimal
public import OEIS

/-!
# Minimum and leaf counts for A402716

The graph reduction, notation and matching lemmas are Po-Han Shih's,
from <https://oeis.org/A402716/a402716.txt>. We evaluate the remaining
minimum and use its equality case to determine the number of centers.
-/

@[expose] public section
namespace CliqueMinimum
open GraphBound GraphBound.MatchGrowth Finset
open scoped Classical

theorem sqrt_leastAt (n : ℕ) (hn : 1 ≤ n) :
    CoverBalance.leastAt n (CoverBalance.value n) n.sqrt :=
  ⟨Nat.sqrt_pos.mpr hn, Nat.sqrt_le_self n, sqrt_optimal n hn⟩

/-- The explicit minimum over all connected graphs, attained for every positive order. -/
theorem graph_minimum (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {w : ℕ | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ GraphBound.OEIS.monomials G = w} (cost n n.sqrt) := by
  have hr := sqrt_leastAt n hn
  refine ⟨GraphBound.OEIS.sharp hn hr, ?_⟩
  rintro _ ⟨G, hc, rfl⟩
  exact GraphBound.OEIS.lower_bound G hc hr

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}

/-- Equality in the exclusive matching case allows Shih's oriented split (§5). -/
theorem split_of_exclusive (hn : 9 ≤ n) (hj : Joined G univ) (he : Exclusive G univ) :
    ∃ A B, univ = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ Indep G B ∧
      (∀ y ∈ B, ∃ i ∈ A, G.Adj i y) ∧ ∀ i ∈ A, 2 ≤ (priv G A B i).card := by
  have hu : 4 ≤ (univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨E, hE⟩ := existsMaximum G univ
  have hchoose : ∀ p : Fin n × Fin n, ∃ y, p ∈ E → Private G univ E p y := by
    intro p
    by_cases h : p ∈ E
    · obtain ⟨y, hy⟩ := he E hE p h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨p.1, fun hp => (h hp).elim⟩
  let f := fun p => (hchoose p).choose
  have hf : ∀ p ∈ E, Private G univ E p (f p) := fun p => (hchoose p).choose_spec
  apply orientedSplit hE he hj (by omega) f hf
  · exact fun p hp _ hy => hE.private_secondary he hj hu hp (hf p hp) hy
  · exact fun p hp q hq hne => hE.no_secondaries hp hq hne (hf p hp) (hf q hq)

/-- Each leaf sees a unique center, so its contribution occurs in exactly one load. -/
theorem owned (hc : ∀ y ∈ B, ∃ i ∈ A, G.Adj i y)
    (hp : ∀ i ∈ A, side G B i = priv G A B i) :
    (∀ y ∈ B, ∃! i, i ∈ A ∧ G.Adj i y) ∧
    (∑ i ∈ A, (side G B i).card) = B.card := by
  have unique : ∀ y ∈ B, ∃! i, i ∈ A ∧ G.Adj i y := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := hc y hy
    have h : y ∈ priv G A B i := hp i hi ▸ mem_side.mpr ⟨hy, hiy⟩
    exact ⟨i, ⟨hi, hiy⟩, fun j hj => (mem_priv.mp h).2 j hj.1 hj.2⟩
  refine ⟨unique, ?_⟩
  have dis : Set.PairwiseDisjoint (A : Set (Fin n)) (side G B) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨hb, hiy⟩ := mem_side.mp hy
    exact hij ((unique y hb).unique ⟨hi, hiy⟩ ⟨hj, (mem_side.mp hz).2⟩)
  rw [← card_biUnion dis]
  congr 1
  ext y
  simp only [mem_biUnion, mem_side]
  exact ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => by
    obtain ⟨i, hi, hiy⟩ := hc y hy
    exact ⟨i, hi, hy, hiy⟩⟩

/-- With no shared leaves, equality forces the unique size and balanced loads. -/
theorem balanced_of_equality (hn : 9 ≤ n) (ha : A.Nonempty)
    (hn' : n = A.card + B.card) (hs : (∑ i ∈ A, (side G B i).card) = B.card)
    (hp : ∀ i ∈ A, side G B i = priv G A B i)
    (he : 2^A.card - A.card + 2^(A.card-1) * ∑ i ∈ A, charge G A B i =
      cost n n.sqrt + 1) :
    A.card = n.sqrt ∧ ∀ i ∈ A, (side G B i).card = (n-n.sqrt)/n.sqrt ∨
      (side G B i).card = (n-n.sqrt)/n.sqrt + 1 := by
  let loads := A.toList.map (fun i => (side G B i).card)
  have hl : loads.length = A.card := by simp [loads]
  have hsum : loads.sum = B.card := (sum_map_toList _ _).trans hs
  have hpos := card_pos.mpr ha
  have hv : CoverBalance.valid n loads := ⟨by omega, by omega⟩
  have hw : CoverBalance.leafChoices loads = ∑ i ∈ A, charge G A B i := by
    simp only [CoverBalance.leafChoices, loads, List.map_map, sum_map_toList, Function.comp_apply]
    exact sum_congr rfl fun i hi => by simp [charge, ← hp i hi]
  have ht : CoverBalance.terms loads = cost n n.sqrt := by
    unfold CoverBalance.terms
    rw [hl, hw]
    have : A.card < 2 ^ A.card := Nat.lt_two_pow_self
    omega
  have hopt := sqrt_leastAt n (by omega)
  obtain ⟨hm, hb⟩ := ((CoverBalance.allocation n (by omega)).2 n.sqrt hopt).2 loads hv |>.2.mp ht
  have hsize := unique_size (n := n) (k := loads.length) (by omega) hm.1 hm.2.1
    (le_antisymm (hm.2.2 _ hopt.1 hopt.2.1) (hopt.2.2 _ hm.1 hm.2.1))
  refine ⟨hl.symm.trans hsize, fun i hi => ?_⟩
  rw [← hsize]
  exact hb _ (List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩)

end CliqueMinimum
