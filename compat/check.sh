#!/usr/bin/env bash
# Verify the exact target on the PR toolchain, without editing that checkout.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
fc=$(cd "${1:?Supply the Formal Conjectures checkout}" && pwd)
src="$root/.lake/packages/graph_bound"
out=$(mktemp -d "$root/.lake/fc-test.XXXXXXXX")
echo "Verification directory: $out"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
pin=2aa27a2c12563542f586da428a8c91a7902968d0
target=6d2404ec3b6b3d0d9fa4d4ac3561815594a50684
cd "$fc"
test "$(git rev-parse HEAD)" = "$target"
test "$(git -C "$src" rev-parse HEAD)" = "$pin"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
echo "Formal Conjectures commit $target"
echo "Graph bound commit $pin"
lean --version
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$base"

# Exact transitive import closure of OEIS, in dependency order. Copy the
# committed sources only. Rebuild every module to avoid reusing old objects.
modules=(
  CliqueCoefficients CoverBalance CoverAllocation EmptyGroup CliqueBridge
  GraphBase CoreDefs Transport SignedCover MatchGrowth GraphConstruction
  IndependentCover JoinedBridge SumCore EdgePolynomial Projection CoreAverage
  PairExchange Stars CoreFamily FirstOrders PairDefs CoreCharge TwoLeaves
  PairStructure AvoidPair Minimum OEIS
)
for mod in "${modules[@]}"; do
  git -C "$src" show "$pin:$mod.lean" > "$out/$mod.lean"
done
for mod in "${modules[@]}"; do
  echo "Compiling $mod"
  lean -R "$out" -o "$out/$mod.olean" "$out/$mod.lean"
done
# Use a distinct namespace for the proof's local copy of the definitions.
# The final module retains and uses the upstream definitions verbatim.
for mod in MaskDefs MaskDecode MaskOrder MaskGraphs MaskSum MaskCount MaskMinimum; do
  sed 's/OeisA402716/MaskCopy/g' "$root/$mod.lean" > "$out/$mod.lean"
  echo "Checking $mod"
  lean -DwarningAsError=true -R "$out" -o "$out/$mod.olean" "$out/$mod.lean"
done
src=FormalConjectures/OEIS/402716.lean
git show "HEAD:$src" > "$out/Original.lean"
python3 - "$out" "$root/compat/replacement.txt" <<'PY'
from pathlib import Path
import sys
out = Path(sys.argv[1])
original = (out / 'Original.lean').read_text()
assert original.count('  sorry\n') == 1 and original.count('public import FormalConjecturesUtil\n') == 1
checked = original.replace('public import FormalConjecturesUtil\n',
                           'public import FormalConjecturesUtil\npublic import MaskMinimum\n')
checked = checked.replace('  sorry\n', Path(sys.argv[2]).read_text())
(out / 'Verified.lean').write_text(checked)
PY
diff -u "$out/Original.lean" "$out/Verified.lean" || test $? = 1
lean -DwarningAsError=true -R "$out" -o "$out/Verified.olean" "$out/Verified.lean"
cat > "$out/StatementCheck.lean" <<'LEAN'
import Verified
/-! Check the axiom set of the original declaration with the replacement proof. -/
#check OeisA402716.clique_with_leaves
#print axioms OeisA402716.clique_with_leaves
LEAN
lean -DwarningAsError=true -R "$out" "$out/StatementCheck.lean" | tee "$out/target-axioms.log"
grep -Fxq "'OeisA402716.clique_with_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/target-axioms.log"
