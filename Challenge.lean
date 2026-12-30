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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Bounds.Defs

/-!
# The minimum and eventual uniqueness for OEIS A402716

For each connected simple graph, expand `1 − ∏_{uv ∈ E} (1 − xᵤxᵥ)`
over the integers and impose `xᵢ² = xᵢ`. We minimize the number of nonzero
coefficients. All orders in the minimum problem are positive.

The first four definitions and the clique-with-leaves statement come from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/OEIS/402716.lean)
under Apache 2.0. We changed the imports and added a direct graph formulation.
The definitions inside `GraphBound` come from
[Po-Han Shih's formalization](https://github.com/stantheman0128/A402716-minimum-support/tree/2aa27a2c12563542f586da428a8c91a7902968d0)
(© 2026 Po-Han Shih, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
They are collected here with new documentation and the same mathematical content.

Shih proved the minimum formula for graphs. Here we relate it to the mask
enumeration, give an explicit optimizer, classify minimizers of order at
least nine and prove that this threshold for uniqueness is sharp.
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

namespace GraphBound
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- No two vertices in the given set are adjacent. -/
def Indep (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y

/-- Neighbors of vertex i in the set B. -/
def side (G : SimpleGraph V) (B : Finset V) (i : V) : Finset V :=
  B.filter fun y => G.Adj i y

namespace EdgePolynomial

/-- Edges induced on U, oriented once each according to a listing of U. -/
def edges (G : SimpleGraph V) (U : Finset V) : Finset (V × V) :=
  (U ×ˢ U).filter fun e => G.Adj e.1 e.2 ∧ U.toList.idxOf e.1 < U.toList.idxOf e.2

/-- The monomial from selecting edges F has one factor per distinct endpoint. -/
def endpoints (F : Finset (V × V)) : Finset V :=
  F.biUnion fun e => {e.1, e.2}

/-- Coefficient of support T in the idempotently reduced product over E.
Selecting F contributes the sign determined by its cardinality. -/
def raw (E : Finset (V × V)) (T : Finset V) : ℤ :=
  ∑ F ∈ E.powerset, if endpoints F = T then (-1 : ℤ)^F.card else 0

/-- Coefficient of support T in one minus the reduced product. -/
def reduced (E : Finset (V × V)) (T : Finset V) : ℤ :=
  (if T = ∅ then 1 else 0) - raw E T

end EdgePolynomial

namespace OEIS
open EdgePolynomial

/-- Number of squarefree monomials with nonzero integer coefficient in
the reduced edge polynomial. The empty support has coefficient zero. -/
def monomials {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (univ.powerset.filter fun T => reduced (edges G univ) T ≠ 0).card

end OEIS
end
end GraphBound

namespace CliqueMinimum
open GraphBound GraphBound.OEIS Finset
open scoped Classical

/-- Number of terms for k clique vertices with the n-k leaves distributed
as evenly as possible. We use this expression for 1 ≤ k ≤ n. -/
def cost (n k : ℕ) : ℕ :=
  2 ^ k - k - 1 + 2 ^ (k - 1) * ((k + (n - k) % k) * 2 ^ ((n - k) / k) - k)

/-- A connected graph attaining the least count among connected graphs of its order. -/
def Extremal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ H : SimpleGraph (Fin n), H.Connected → monomials G ≤ monomials H

/-- Partition into a clique A of d centers and independent leaves B.
Every leaf has one center, and each center has q or q+1 leaves. -/
def Shape {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (d q : ℕ) : Prop :=
  univ = A ∪ B ∧ Disjoint A B ∧ A.card = d ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → G.Adj i j) ∧ Indep G B ∧
  (∀ y ∈ B, ∃! i, i ∈ A ∧ G.Adj i y) ∧
  (∀ i ∈ A, (side G B i).card = q ∨ (side G B i).card = q+1)

end CliqueMinimum

namespace OeisA402716

/-- The mask minimum equals the minimum clique-with-leaves cost over
all positive center counts and all weak compositions of the remaining order. -/
theorem clique_with_leaves (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {v : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ l : Fin k → ℕ,
      (∑ i, l i) = n - k ∧ v = 2 ^ k - k - 1 + 2 ^ (k - 1) * ∑ i, (2 ^ l i - 1)}
      (a n) := by
  sorry

/-- The same integer is exactly the minimum of the reduced support count over
all connected simple graphs on n vertices, including the singleton case. -/
theorem graph_minimum (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {w : ℕ | ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ GraphBound.OEIS.monomials G = w} (a n) := by
  sorry

/-- One optimal choice of the number of centers is the integer square root. -/
theorem exact_value (n : ℕ) (hn : 1 ≤ n) : a n = CliqueMinimum.cost n n.sqrt := by
  sorry

end OeisA402716

namespace CliqueMinimum

/-- Every minimizer on at least nine vertices consists of a clique with
floor-square-root many centers and leaves distributed as evenly as possible. -/
theorem classify {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 9 ≤ n) (hG : Extremal G) :
    ∃ A B, Shape G A B n.sqrt ((n - n.sqrt) / n.sqrt) := by
  sorry

/-- At order eight at least two nonisomorphic connected graphs attain the minimum. -/
theorem eight :
    ∃ G H : SimpleGraph (Fin 8), Extremal G ∧ Extremal H ∧ IsEmpty (G ≃g H) := by
  sorry

/-- Nine is the least order from which a minimizer exists and is unique
up to isomorphism at every order. Some smaller orders also have uniqueness. -/
theorem sharp_threshold :
    IsLeast {N : ℕ | ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), Extremal G ∧
      ∀ H : SimpleGraph (Fin n), Extremal H → Nonempty (G ≃g H)} 9 := by
  sorry

end CliqueMinimum
