#!/usr/bin/env bash
# Clean replay. Needs only Lean 4.37.1, no Mathlib. usage: bash check.sh
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1'
for f in Powers.lean Pairs.lean Longest.lean; do
  if grep -nE '\b(sorry|admit|native_decide|unsafe|axiom)\b' "$f"; then exit 1; fi
  lean -j1 -DwarningAsError=true "$f"
done
