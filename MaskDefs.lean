/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import OEIS

/-!
Exact graph enumeration and support-count definitions from Google DeepMind
Formal Conjectures, OEIS/402716.lean (afa871bc41c37d66121cea679f4e2c3553ac5e7a).
This file keeps those definitions and adds an interpretation on finite vertex sets.
-/

@[expose] public section

namespace OeisA402716

/-- Order vertices so each vertex after the first has an earlier neighbour.
Such an order exists by growing a connected set one vertex at a time. Conversely
every such order gives a connected graph. Store pairs of the vertex bit and
the mask of its earlier neighbours, in reverse order. -/
def graphs : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (graphs n).flatMap fun g ↦
    ((List.range (2 ^ n)).filter fun m ↦ n == 0 || m != 0).map fun m ↦ (2 ^ n, m) :: g

/-- Alternating sum over independent subsets of the mask $S$. Split according
to whether the last vertex belongs to the subset. Including it deletes all
its neighbours among the remaining vertices and reverses the sign. -/
def alternating : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 1
  | (b, m) :: g, s =>
    if s &&& b = 0 then alternating g s
    else alternating g s - alternating g (s - (s &&& m))

/-- On a Boolean input the edge polynomial is one minus the indicator of
independence. By inclusion-exclusion, the coefficient for a nonempty support
$S$ is $(-1)^{|S|+1}$ times the alternating sum. Its constant term is zero. -/
def terms (n : ℕ) (g : List (ℕ × ℕ)) : ℕ :=
  ((List.range (2 ^ n)).filter fun s ↦ s != 0 && alternating g s != 0).length

/-- Minimise over connected graphs up to relabelling. -/
def a (n : ℕ) : ℕ :=
  (graphs n).foldl (fun best g ↦ min best (terms n g)) (2 ^ n)

end OeisA402716

namespace MaskBridge
open Finset GraphBound

/-- Extend a decoding by one new vertex for the next bit. -/
def pushBit {V : Type} [DecidableEq V] (n : ℕ) (x : V) (d : ℕ → Finset V) (s : ℕ) :=
  if s &&& 2 ^ n = 0 then d s else insert x (d s)

/-- A list of masks describes the induced graph on U. The decoding d
reads just the first n bits, even for inputs outside the enumeration. -/
inductive Rep {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ℕ → List (ℕ × ℕ) → Finset V → (ℕ → Finset V) → Prop
  | nil : Rep G 0 [] ∅ (fun _ => ∅)
  | step {n : ℕ} {g : List (ℕ × ℕ)} {U : Finset V} {d : ℕ → Finset V}
      {x : V} {m : ℕ} (h : Rep G n g U d) (hx : x ∉ U)
      (hm : m < 2 ^ n) (ha : ∀ y ∈ U, G.Adj x y ↔ y ∈ d m) :
      Rep G (n+1) ((2^n,m)::g) (insert x U) (pushBit n x d)

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {n : ℕ} {g : List (ℕ × ℕ)} {U : Finset V} {d : ℕ → Finset V}

theorem Rep.size (h : Rep G n g U d) : U.card = n := by
  induction h with
  | nil => rfl
  | step _ hx _ _ ih => rw [card_insert_of_notMem hx, ih]

theorem Rep.sub (h : Rep G n g U d) (s : ℕ) : d s ⊆ U := by
  induction h with
  | nil => exact Subset.rfl
  | step _ _ _ _ ih =>
    unfold pushBit
    split
    · exact ih.trans (subset_insert _ _)
    · exact insert_subset_insert _ ih

theorem Rep.zero (h : Rep G n g U d) : d 0 = ∅ := by
  induction h with
  | nil => rfl
  | step _ _ _ _ ih => simp [pushBit, ih]

end MaskBridge
