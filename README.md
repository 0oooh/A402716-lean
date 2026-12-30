# Extremal and Second-Extremal Values of the Support of an Idempotent Edge Polynomial

[![Zenodo DOI 10.5281/zenodo.25793113](https://zenodo.org/badge/DOI/10.5281/zenodo.25793113.svg)](https://doi.org/10.5281/zenodo.25793113)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-384657)](lean-toolchain)
[![OEIS A402716](https://img.shields.io/badge/OEIS-A402716-374F42)](https://oeis.org/A402716)

**Seohyeon Chang** · [Preprint (PDF)](https://zenodo.org/records/25793113/files/Chang-A402716-v1.pdf) · [Lean proofs](#proof-guide) · [Reproduce](#reproduce) · [Supplement (ZIP)](https://zenodo.org/records/25793113/files/A402716-supplement.zip?download=1)

For a connected simple graph $G$, how few monomials can a polynomial use to detect whether a set of vertices contains an edge? What is the next possible count?

Expand the following polynomial over the integers, collect like terms and count the nonzero monomials.

$$
1-\prod_{uv\in E(G)}(1-x_u x_v),\qquad x_v^2=x_v.
$$

The minimum is attained by a clique on $\lfloor\sqrt n\rfloor$ vertices with the remaining vertices distributed as evenly as possible as pendant leaves. For $n\ge 9$ this is the unique minimizer up to isomorphism. At order eight there are three minimizing trees, each with 29 terms.

**The second distinct value** has a four-case formula for $n\ge16$. At $n=19$, adding an edge is cheaper than moving a leaf.

| Graph on 19 vertices | Terms |
| --- | ---: |
| Four centers with 3, 4, 4, 4 leaves | 427 |
| Join the first center to a leaf of another center, keeping the original edge | **487** |
| Redistribute the leaves to give counts 3, 3, 4, 5 | 491 |

[The Lean proof for 19 vertices](supplement/A402716-gap/SecondValue.lean#L60) shows that no connected graph has a count strictly between 427 and 487.

## Proof guide

| Result | Scope | Start here |
| --- | --- | --- |
| Minimum in closed form | $n\ge1$ | [`minimum_formula`](supplement/A402716-gap/Explicit.lean#L13) |
| Unique minimizer up to isomorphism | $n\ge9$ | [`unique_extremizer`](Classification.lean#L63) |
| Three distinct minimizing trees | $n=8$ | [`three_eight`](supplement/A402716-gap/ThreeEight.lean#L16) |
| Second distinct value | $n\ge16$ | [`second_value`](supplement/A402716-gap/SecondValue.lean#L41) and [`second_masks`](supplement/A402716-gap/SecondValue.lean#L50) |
| Four cases for the gap | $n\ge16$ | [`target_formula`](supplement/A402716-gap/GapArithmetic.lean#L138) |

The paper gives the proofs of uniqueness at the second value (Corollary 7), the labeled counts (Section 4 and Appendix A) and the completeness of the list at order eight (Appendix A). The table identifies what Lean verifies. See the [extension guide](supplement/A402716-gap/README.md) for the construction and lower-bound arguments.

### The minimum and its equality cases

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
  [ThreeEight.lean](supplement/A402716-gap/ThreeEight.lean) adds the third tree.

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

Install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.10 or later. Use a full clone so the base revision cited in the paper is available. The initial build downloads the pinned dependencies.

```sh
git clone https://github.com/0oooh/A402716-lean.git
cd A402716-lean
git worktree add --detach ../A402716-base 2edc6e9da9360de3adec50e1ec4f59e7284f3288
(cd ../A402716-base && lake exe cache get && bash verify.sh)
bash supplement/A402716-gap/verify.sh "$PWD/../A402716-base"
```

The extension checks that its base is a clean checkout at [`2edc6e9`](https://github.com/0oooh/A402716-lean/tree/2edc6e9da9360de3adec50e1ec4f59e7284f3288). The separate worktree keeps that revision intact while the extension remains available in the main checkout. The two scripts check eight principal axiom reports and [28 additional reports](supplement/A402716-gap/axioms.log), respectively.

### Independent finite checks

From the same repository root, run

```sh
python3 supplement/check_eight.py
python3 supplement/check_gap.py
```

The [first check](supplement/check_eight.py) enumerates all 11,117 connected isomorphism classes at order eight. The [second check](supplement/check_gap.py) compares candidate costs with the gap formula through order 50,000. See [the archived instructions](supplement/README.md) for expected outputs.

### Base project only

To build only the original results on the current branch, run `lake exe cache get` and `bash verify.sh` at the repository root.

The underlying Lean commands are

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

## Citation and credits

Seohyeon Chang (2026). *Extremal and Second-Extremal Values of the Support of an Idempotent Edge Polynomial*. Preprint and supplement, v1.0.0. Zenodo. [doi:10.5281/zenodo.25793113](https://doi.org/10.5281/zenodo.25793113).

[Paweł Kwaczyński's OEIS entry](https://oeis.org/A402716) asks about the
minimum. [Po-Han Shih's preprint](https://oeis.org/A402716/a402716.pdf)
proves that a balanced clique construction attains it. Page 1 distinguishes
the question of classifying all minimizers. This project builds on
[Shih's Lean development](https://github.com/stantheman0128/A402716-minimum-support/tree/2aa27a2c12563542f586da428a8c91a7902968d0),
pinned as a dependency. Shih's paper and code are © 2026 Po-Han Shih,
available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The dependency's sources are unmodified and built here with Mathlib 4.36.0.
The original project contributions are licensed under [Apache 2.0](LICENSE). Shih's definitions reproduced in the
statement file retain their CC BY 4.0 attribution.

The [supplement](supplement/) is an unchanged copy of the files in the
[Zenodo deposit](https://doi.org/10.5281/zenodo.25793113), distributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the
[extension credits](supplement/A402716-gap/README.md#credits) for adapted arguments.
The paper describes the use of OpenAI Codex for the mathematical arguments,
formal proofs, computational checks and manuscript preparation.
