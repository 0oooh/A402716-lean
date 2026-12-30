# Uniqueness of minimizing graphs for OEIS A402716

Seohyeon Chang ([0oooh](https://github.com/0oooh)) · Lean 4.36.0 · [Main theorems](Complete.lean) · [Reproduce](#reproduce)

For a connected simple graph on `n` vertices, expand
`1 − ∏_{uv ∈ E} (1 − xᵤxᵥ)` with integer coefficients and reduce by
`xᵢ² = xᵢ`. Count the monomials left after collecting like terms.

**For every n ≥ 9, there is exactly one minimizing graph up to isomorphism.**
Take a clique on ⌊√n⌋ vertices. Attach each remaining vertex to a single
clique vertex, with the leaf counts at any two centers differing by at most one.
The threshold is sharp. At eight vertices two nonisomorphic trees both
attain the minimum of 29. At nine vertices only the triangle with two
leaves at each vertex attains the minimum of 40.

[Paweł Kwaczyński's OEIS entry](https://oeis.org/A402716) asks about the
minimum. [Po-Han Shih's preprint](https://oeis.org/A402716/a402716.pdf)
proves that a balanced clique construction attains it. Page 1 distinguishes
the question of classifying all minimizers. This project builds on
[Shih's Lean development](https://github.com/stantheman0128/A402716-minimum-support/tree/2aa27a2c12563542f586da428a8c91a7902968d0),
pinned as a dependency. Shih's paper and code are © 2026 Po-Han Shih,
available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The dependency's sources are unmodified and built here with Mathlib 4.36.0.
The extension was developed with OpenAI Codex. Our contributions are
licensed under [Apache 2.0](LICENSE). Shih's definitions reproduced in the
statement file retain their CC BY 4.0 attribution.
No priority or external peer review is claimed.

## Proof guide

- [Complete.lean](Complete.lean) collects three conclusions. The minimum in
  the mask formulation is attained by a clique with leaves
  (`OeisA402716.clique_with_leaves`), its value is `cost n n.sqrt`
  (`OeisA402716.exact_value`), and the least order from which uniqueness
  always holds is nine (`CliqueMinimum.sharp_threshold`).
- [Classification.lean](Classification.lean) defines optimality by comparison
  with every connected graph of the same order. `classify` gives the structure.
  `unique_extremizer` proves existence and uniqueness up to isomorphism.
- [Optimal.lean](Optimal.lean) compares consecutive clique sizes. The balanced
  cost is minimized at ⌊√n⌋ for n ≥ 1, uniquely among sizes for n ≥ 4.
  [GraphMinimum.lean](GraphMinimum.lean) applies this to Shih's result.
- [Exclusive.lean](Exclusive.lean) rules out a maximum matching with a pair
  lacking a private witness. The two-center cost is strictly suboptimal
  from order nine onward.
- [Clique.lean](Clique.lean) shows that a missing edge between centers forces
  extra terms. [Private.lean](Private.lean) makes the lower bound strict
  when a neighbor is shared. Equality then forces the balanced leaf counts.
- [Isomorphism.lean](Isomorphism.lean) matches centers with the same leaf
  counts and extends this matching to a graph isomorphism.
- [Eight.lean](Eight.lean) checks the two trees using explicit masks.
  Only the independent Python enumeration asserts that there are exactly
  three minimizing classes at order eight.

## Matching the Formal Conjectures statement

[MaskDefs.lean](MaskDefs.lean) includes four definitions from
[Formal Conjectures, OEIS 402716](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/OEIS/402716.lean).
These definitions and the target statement are © 2026 The Formal Conjectures
Authors, under the [Apache License 2.0](LICENSE).
Imports and surrounding text have been adapted for this standalone project.

1. [MaskDecode.lean](MaskDecode.lean) identifies masks with subsets and
   proves that subtracting the selected neighbors removes exactly those vertices.
2. [MaskOrder.lean](MaskOrder.lean) encodes every connected graph.
   [MaskGraphs.lean](MaskGraphs.lean) proves that every listed graph is connected.
3. [MaskSum.lean](MaskSum.lean) proves the alternating-sum recurrence.
   [MaskCount.lean](MaskCount.lean) equates both support counts.
4. [MaskMinimum.lean](MaskMinimum.lean) identifies the two sets of attainable
   values and transfers Shih's theorem to the fold over masks. The proof of
   this minimum is independent of the uniqueness theorem.

## Reproduce

With Git, Bash and [elan](https://github.com/leanprover/elan) installed,
run the following commands with network access for the dependencies.

```sh
git clone https://github.com/0oooh/A402716-lean.git
cd A402716-lean
lake exe cache get
bash verify.sh
```

The script builds the project and checks the axiom reports for the main
results. The underlying Lean commands are

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions, statements and axiom reports.
The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Checking the six statements

[Challenge.lean](Challenge.lean) states the six results with only Mathlib
imports. Each statement has a deliberate `sorry` for Comparator.
[Solution.lean](Solution.lean) supplies all six proofs without importing
the challenge. Its `OeisA402716.graph_minimum` identifies the mask output
with the least support size of a connected graph for every positive order.
The proof development has no placeholders.

Run `lake build Challenge Solution` to build both sides separately.
The [Palomar preflight](.github/workflows/palomar.yml) uses
[comparator.json](comparator.json) to compare their statements and check
the proofs. [formalization.yaml](formalization.yaml) records the sources,
scope and use of AI.

### Optional check against the submitted file on Lean 4.36.0

First complete the standalone build above. It supplies the pinned
`graph_bound` source files used by the compatibility check.
To check the exact statement in
[the PR commit](https://github.com/0oooh/formal-conjectures/commit/6d2404ec3b6b3d0d9fa4d4ac3561815594a50684),
prepare a separate checkout of that commit with its Lean dependencies and
`FormalConjecturesUtil` built. With Bash, Python 3, Git and elan, run

```sh
bash compat/check.sh /path/to/formal-conjectures
```

The script recompiles Shih's pinned sources and the mask proof in a fresh
directory under `.lake`. It uses a separate namespace for the local copies of
the four definitions. It then reads the PR file from Git, adds one import and
replaces the proof hole with [the transfer proof](compat/replacement.txt).
The transfer establishes equality of the two recursive enumerators and
alternating sums by induction. The script prints the diff and checks the
axioms of the original declaration. It leaves the submitted file unchanged.

## Small orders

Run `python3 check_small.py` with Python 3.10 or later for an independent
enumeration. The Lean proof does not use the enumeration.

| Vertices | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Minimum | 0 | 1 | 3 | 5 | 9 | 13 | 21 | 29 |
| Minimizing isomorphism classes | 1 | 1 | 1 | 1 | 2 | 2 | 4 | 3 |

For eight vertices, two adjacent centers with three leaves each and a star
with three of its four edges subdivided once have different degree sequences.
[Eight.lean](Eight.lean) proves that both are minimizers.
