#!/usr/bin/env bash
# Usage: bash verify.sh /path/to/A402716-lean
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$src/../../A402716}"
rev=2edc6e9da9360de3adec50e1ec4f59e7284f3288
if [[ $(git rev-parse HEAD) != "$rev" ]] || [[ -n $(git status --porcelain --untracked-files=no) ]]; then
  echo "Use a clean checkout of 0oooh/A402716-lean at $rev." >&2
  exit 1
fi
lean --version
lake build Complete
out=$(mktemp -d "${TMPDIR:-/tmp}/a402716-proof.XXXXXXXX")
export A4_SOURCE="$src" A4_OUT="$out"
lake env bash -euo pipefail -c '
  export LEAN_PATH="$A4_OUT:$LEAN_PATH"
  for mod in GapDefs GapArithmetic Imbalance Rows ShapeValue UpperBuild SharedBuild Attain Missed Surplus ChargeBounds NoShare SecondValue Explicit ThreeEight; do
    echo "Checking $mod"
    lean -DwarningAsError=true -R "$A4_SOURCE" -o "$A4_OUT/$mod.olean" "$A4_SOURCE/$mod.lean" | tee -a "$A4_OUT/audit"
  done
'
for name in local_pos bounded target_other target_formula target_eq_runner target_strict \
  imbalance shared_rows missing_rows shape_value balanced_build shift_build shared_build three attain \
  missed charge_lower shared_charge fixed_floor has_share no_share lower_second second_value second_masks nineteen minimum_formula second_candidates three_eight; do
  case "$name" in
    bounded|three) expected="[propext, Quot.sound]" ;;
    *) expected="[propext, Classical.choice, Quot.sound]" ;;
  esac
  entry="'CliqueMinimum.Second.$name' depends on axioms: $expected"
  grep -Fqx "$entry" "$out/audit" || { echo "Unexpected axioms or missing report for $name" >&2; exit 1; }
done
test "$(grep -c 'depends on axioms' "$out/audit")" = 28
echo "All 28 axiom reports matched."
echo "Build directory: $out"
