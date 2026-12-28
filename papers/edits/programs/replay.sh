#!/usr/bin/env bash
# Python 3 standard library and Lean 4.37.1 without Mathlib. About twenty seconds.
set -euo pipefail
cd "$(dirname "$0")"
python3 -I blocks.py
python3 -I check.py
sha256sum -c LEAN.sha256
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
export LEAN_PATH=$t
{ lean -o "$t/Terminal.olean" lean/Terminal.lean; lean lean/Family.lean; lean lean/Density.lean; } | tee "$t/report"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$t/report")" = 11
test "$(wc -l < "$t/report")" = 11
