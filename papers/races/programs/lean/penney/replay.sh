#!/usr/bin/env bash
# Run with Lean 4.37.1 on PATH. The optional argument is the certificate directory.
set -eo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1'
sha256sum -c LEAN.sha256
files=(Reply.lean Starts.lean Scan.lean Odds.lean Tails.lean Finite.lean)
# Check together, replacing in-file audit queries with queries for every public theorem.
{
  echo 'import Std'
  sed -e '/^import Std$/d' -e '/^#print axioms /d' "${files[@]}"
  awk '$1=="theorem" {print "#print axioms Penney."$2}' "${files[@]}"
} | lean --stdin | python3 -c '
import sys
n=0
for line in sys.stdin:
    print(line,end="")
    if "depends on axioms:" in line:
        names=set(line.split("[")[-1].split("]")[0].split(", "))
        if names-{"propext","Classical.choice","Quot.sound"}:
            raise SystemExit("Unexpected axiom")
        n+=1
    elif "does not depend on any axioms" in line:
        n+=1
print("Public theorem reports",n)
if n!=sum(line.startswith("theorem ") for f in sys.argv[1:] for line in open(f)):
    raise SystemExit("Report count mismatch")
' "${files[@]}"
if [[ $# -gt 0 ]]; then
  root=$PWD
  cd "$1"
  sha256sum -c "$root/CERT.sha256"
  python3 -IB check.py
fi
