# Uniqueness of minimizing graphs for OEIS A402716

For a connected simple graph on `n` vertices, expand
`1 − ∏_{uv ∈ E} (1 − xᵤxᵥ)` with integer coefficients and reduce by
`xᵢ² = xᵢ`. Count the monomials left after collecting like terms.

**For every n ≥ 9, there is exactly one minimizing graph up to isomorphism.**
Take a clique on ⌊√n⌋ vertices. Attach each remaining vertex to a single
clique vertex, with the leaf counts at any two centers differing by at most one.

[Paweł Kwaczyński's OEIS entry](https://oeis.org/A402716) asks about the
minimum. [Po-Han Shih's preprint](https://oeis.org/A402716/a402716.pdf)
proves that a balanced clique construction attains it. Page 1 distinguishes
the question of classifying all minimizers. This project builds on
[Shih's Lean development](https://github.com/stantheman0128/A402716-minimum-support/tree/2aa27a2c12563542f586da428a8c91a7902968d0),
pinned as a dependency. Shih's paper and code are © 2026 Po-Han Shih,
available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The dependency is unmodified. The extension was developed with OpenAI Codex.
No priority or external peer review is claimed.

## Proof guide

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

## Reproduce

With Git and elan installed, run from this directory with network access for
dependencies. The toolchain is Lean 4.34.0.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) prints the definitions, statements and axiom reports.
The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Small orders

Run `python3 check_small.py` with Python 3.10 or later for an independent
enumeration. The Lean proof does not use the enumeration.

| Vertices | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Minimum | 0 | 1 | 3 | 5 | 9 | 13 | 21 | 29 |
| Minimizing isomorphism classes | 1 | 1 | 1 | 1 | 2 | 2 | 4 | 3 |

For eight vertices, two adjacent centers with three leaves each and a star
with three of its four edges subdivided once both give 29 terms. They have
different degree sequences. For nine vertices, the only minimizer is a
triangle with two leaves per vertex, giving 40 terms.
