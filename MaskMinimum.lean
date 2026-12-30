module

public import MaskCount
public import MaskGraphs
public import MaskOrder
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The minimum over masks equals the minimum over connected simple graphs

The graph correspondence is proved in both directions. The proof ends with
the exact expression for weak compositions used in Formal Conjectures.
-/

@[expose] public section
namespace MaskBridge
open Finset GraphBound GraphBound.OEIS OeisA402716

/-- The two representations give exactly the same set of candidate values. -/
theorem candidates (n : ℕ) (hn : 1 ≤ n) :
    {z : ℕ | ∃ g ∈ graphs n, OeisA402716.terms n g = z} =
    {z : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ monomials G = z} := by
  ext z
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨G,U,d,h,hj⟩ := realize hn hg
    obtain ⟨H,hc,ht⟩ := relabel G h.size hj
    exact ⟨H, (joined_univ H).mp hc, (monomials_eq H).trans (ht.trans h.count.symm)⟩
  · rintro ⟨G,hc,rfl⟩
    obtain ⟨g,hg,d,h⟩ := encode hc
    exact ⟨g, hg, h.count.trans (monomials_eq G).symm⟩

private theorem le_minimum {α : Type} (f : α → ℕ) (xs : List α) (v b : ℕ) :
    v ≤ xs.foldl (fun t x => min t (f x)) b ↔ v ≤ b ∧ ∀ x ∈ xs, v ≤ f x := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

/-- Every possible graph count is bounded by the initial fold value. -/
theorem upper (n : ℕ) (g : List (ℕ × ℕ)) : OeisA402716.terms n g ≤ 2 ^ n := by
  unfold OeisA402716.terms
  exact (List.length_filter_le _ _).trans (List.length_range.le)

/-- The minimum selected by the bit-mask program has the same value as any
attained minimum over connected graphs on Fin n. -/
theorem a_eq {n v : ℕ} (hn : 1 ≤ n)
    (h : IsLeast {z : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ monomials G = z} v) :
    a n = v := by
  rw [← candidates n hn] at h
  obtain ⟨⟨g,hg,hv⟩,hl⟩ := h
  have test (w : ℕ) : w ≤ a n ↔ w ≤ 2 ^ n ∧
      ∀ x ∈ graphs n, w ≤ OeisA402716.terms n x :=
    le_minimum (OeisA402716.terms n) (graphs n) w (2 ^ n)
  apply le_antisymm
  · exact ((test _).mp le_rfl).2 g hg |>.trans_eq hv
  · exact (test _).mpr ⟨hv ▸ upper n g, fun x hx => hl ⟨x,hx,rfl⟩⟩

theorem leafSet (n : ℕ) :
    {w : ℕ | ∃ l : List ℕ, CoverBalance.valid n l ∧ CoverBalance.terms l = w} =
    {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)} := by
  have ofFn_terms {k : ℕ} (l : Fin k → ℕ) :
      CoverBalance.terms (List.ofFn l) =
      2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1) := by
    simp only [CoverBalance.terms, CoverBalance.leafChoices, List.length_ofFn,
      List.map_ofFn, Fin.sum_ofFn, Function.comp_def]
  ext v
  constructor
  · rintro ⟨xs, ⟨hk,hs⟩, rfl⟩
    let l : Fin xs.length → ℕ := fun i => xs[i.val]
    have hx : List.ofFn l = xs := List.ofFn_getElem
    refine ⟨xs.length, hk, by omega, l, ?_, ?_⟩
    · rw [← Fin.sum_ofFn, hx]
      omega
    · have eq := ofFn_terms l
      rw [hx] at eq
      exact eq
  · rintro ⟨k,hk,hkn,l,hl,rfl⟩
    refine ⟨List.ofFn l, ?_, ofFn_terms l⟩
    simp only [CoverBalance.valid, List.length_ofFn, Fin.sum_ofFn]
    omega

/-- The clique-with-leaves conjecture with exactly the graph and cost
definitions used by DeepMind, derived from Po-Han Shih's graph theorem. -/
theorem solved (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  obtain ⟨r, _, hg, hl⟩ := GraphBound.OEIS.A402716 n hn
  rw [a_eq hn hg, ← leafSet]
  exact hl

end MaskBridge
