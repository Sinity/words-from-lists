#!/usr/bin/env bash
# Python 3.10 or later (standard library) and g++. About 80 seconds. With Lean 4.37.1 also: lean lean/FourLetters.lean
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
python3 merged.py
python3 verify.py | tail -1
python3 check.py
python3 nine.py
python3 lean/emit.py > "$t/data" && python3 -c 'import sys; assert open(sys.argv[1]).read() in open("lean/FourLetters.lean").read()' "$t/data" && echo 'FourLetters.lean contains the list of emit.py'
python3 lower.py | tail -3
g++ -O2 -std=c++17 -o "$t/orders" orders.cc
"$t/orders" 4 5
"$t/orders" 4 6
mkdir "$t/lean"
python3 certificate.py "$t/lean" && (cd "$t/lean" && sha256sum -c) < CERTIFICATE.sha256
