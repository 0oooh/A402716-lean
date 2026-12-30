# Lean 4 supplement for the first two values of A402716

This extension accompanies *Extremal and Second-Extremal Values
of the Support of an Idempotent Edge Polynomial* by Seohyeon Chang.
The files extend [A402716-lean at 2edc6e9](https://github.com/0oooh/A402716-lean/tree/2edc6e9da9360de3adec50e1ec4f59e7284f3288).
They are separate from the published repository at that revision.

## Reproduce

With elan, Git and Bash, start in the extracted folder containing this file.
The base project pins Lean and Mathlib 4.36.0. The first build needs network
access to retrieve the pinned dependencies and their caches.

```sh
git clone https://github.com/0oooh/A402716-lean.git
git -C A402716-lean checkout --detach 2edc6e9da9360de3adec50e1ec4f59e7284f3288
(cd A402716-lean && lake exe cache get && bash verify.sh)
bash verify.sh "$PWD/A402716-lean"
```

The local verification script builds the base module, compiles the 15
supplement files in a fresh directory with warnings treated as errors,
and checks 28 axiom reports. The reference run is in [axioms.log](axioms.log).
The two arithmetic bounds `bounded` and `three` use only `propext` and
`Quot.sound`. The other reports also include `Classical.choice`.

## What is proved

All names below belong to `CliqueMinimum.Second`.

- [Explicit.lean](Explicit.lean) has `minimum_formula` for every positive
  order and `second_candidates` for all orders at least 16.
- [GapDefs.lean](GapDefs.lean) defines `formula` (the four cases in
  Theorem 2), `target` (the three candidates in Proposition 6), and
  `runner` (the minimum plus the stated gap).
- [GapArithmetic.lean](GapArithmetic.lean) proves that these give the
  same second value and that it strictly exceeds the minimum.
- [Attain.lean](Attain.lean) uses [UpperBuild.lean](UpperBuild.lean)
  and [SharedBuild.lean](SharedBuild.lean) to exhibit connected graphs.
- The lower bound combines [Missed.lean](Missed.lean) for a missed matching
  pair with [ChargeBounds.lean](ChargeBounds.lean) and
  [NoShare.lean](NoShare.lean) for the oriented partition. Their inputs
  are [Imbalance.lean](Imbalance.lean), [ShapeValue.lean](ShapeValue.lean),
  [Surplus.lean](Surplus.lean) and [Rows.lean](Rows.lean).
- [SecondValue.lean](SecondValue.lean) assembles the proof.
  `second_value` uses the polynomial over all connected simple graphs.
  `second_masks` uses the Formal Conjectures mask definitions.
  `nineteen` shows that 487 is the least attainable count above 427
  on 19 vertices.
- [ThreeEight.lean](ThreeEight.lean) proves `three_eight`. It exhibits
  three pairwise nonisomorphic minimizing trees at order eight.
  The proof that this list is exhaustive is in Appendix A of the paper.

Corollary 7 (classification at the second value) and the labeled count
in Section 4 are handwritten arguments. Neither is used by these proofs.
This verification does not establish priority or peer review.

## Credits

The proof uses and adapts the matching, weight and row arguments in
[Po-Han Shih's preprint](https://oeis.org/A402716/a402716.pdf) and
[Lean project](https://github.com/stantheman0128/A402716-minimum-support/tree/2aa27a2c12563542f586da428a8c91a7902968d0),
© 2026 Po-Han Shih, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The supplement keeps track of additional terms in those arguments and
constructs three families of examples. The base project credits the
Formal Conjectures authors for the mask definitions. OpenAI Codex
assisted substantially in deriving and formalizing the results.
