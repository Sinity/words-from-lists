#!/usr/bin/env bash
# Run in the pinned Lake environment described in README.md.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/Endpoint.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/Endpoint.lean"
cd "$out"
sha256sum Endpoint.lean
lean -j1 -o Endpoint.olean Endpoint.lean
names=(Nonchalant.{copies_of_failure,doubling,exponential,window,advance,infinite_of_pools}
       Seed.{start_ok,reached,terminal_blocked,stops,refutation,different_start})
{
  echo 'import Endpoint'
  printf '#check %s\n' "${names[@]}"
  printf '#print axioms %s\n' "${names[@]}"
} > Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
