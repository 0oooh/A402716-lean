# Proofs and finite checks for A402716

This supplement accompanies Seohyeon Chang, *Extremal and Second-Extremal
Values of the Support of an Idempotent Edge Polynomial*. The files can be
used without the TeX source. No graph database or proprietary software is
required. Use Bash, Git, elan and Python 3.10 or later. The first build
uses the network to obtain the Lean toolchain and pinned dependencies.

## Reproduce the proofs

From the directory containing this file, run

    git clone https://github.com/0oooh/A402716-lean.git
    git -C A402716-lean checkout --detach 2edc6e9da9360de3adec50e1ec4f59e7284f3288
    (cd A402716-lean && lake exe cache get && bash verify.sh)
    bash A402716-gap/verify.sh "$PWD/A402716-lean"

The first project checks the minimum and the classification from order
nine. The last command builds 15 additional modules with warnings treated
as errors and checks 28 axiom reports. See A402716-gap/README.md for
theorem names, credits and the reference log. The scripts check the Lean
statements. The reader can compare these with Section 7 of the paper.
In particular, the classification at the second value, the labeled counts
and the exhaustiveness argument in Appendix A are handwritten proofs.

## Independent finite checks

    python3 check_eight.py
    python3 check_gap.py

Both scripts use the standard library. Run with Python assertions enabled.
The reference outputs are eight.txt and gap.txt. The first script
enumerates all connected graphs on eight vertices up to isomorphism,
then compares two coefficient calculations for every class. It finds three
minimizers, with 17,360 distinct labeled copies in total. The second
evaluates 32 examples of orders 16 through 22, compares the candidate
and explicit gap formulas through order 50,000, and checks finite ranges
of the inequalities in the proof. The general lower bound uses no finite
enumeration.

OpenAI Codex assisted with mathematical arguments, Lean formalization,
computational checks and manuscript preparation. All code needed for the
additional checks is included. No AI service is needed to rerun them.
