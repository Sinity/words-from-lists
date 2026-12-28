#!/usr/bin/env bash
# From the pinned Lake project, run lake env bash /path/to/check.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/Rotation.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/Rotation.lean"
cd "$out"
sha256sum Rotation.lean
lean -j1 -o Rotation.olean Rotation.lean
names=(Rotation.{tie,atMostOne,atLeastTwo,strict_next,step_bounds,finite_bound,strict_of_overlaps,two_overlap,strict_second,conditional_advantage})
{
  echo 'import Rotation'
  printf '#check %s\n' "${names[@]}"
  printf '#print axioms %s\n' "${names[@]}"
} > Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -F "'$name' " audit.log |
    grep -Eq "^'[^']+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} theorem reports."
