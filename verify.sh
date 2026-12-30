#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
report=$(mktemp .lake/axioms.XXXXXXXX)
lake env lean -DwarningAsError=true Audit.lean | tee "$report"
for theorem in GraphBound.OEIS.A402716 OeisA402716.clique_with_leaves \
    OeisA402716.graph_minimum OeisA402716.exact_value \
    CliqueMinimum.classify CliqueMinimum.unique_extremizer \
    CliqueMinimum.eight CliqueMinimum.sharp_threshold; do
  expected="'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! grep -Fqx "$expected" "$report"; then
    echo "Missing or unexpected axiom report for $theorem" >&2
    exit 1
  fi
done
echo "All eight principal axiom reports matched. Log saved at $report"
