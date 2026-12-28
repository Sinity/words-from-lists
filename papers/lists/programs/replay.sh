#!/usr/bin/env bash
# Python 3.10 or later (standard library) and g++ with C++20.
#   ./replay.sh PART...   parts, each of which can run beside the others:
#   new      what the merged paper adds, against exact small cases          1 min
#   long     Sections 6 to 9: constants, gap words, both payers             4 min
#   three    Section 10, the finite check                                   4 min
#   two      Section 11, the table and its tests                            1 min
#   four     Section 12, the certificate for squares and q = 4              1 min, 420 MB
#   squares  Section 13, the certificate for squares and q = 3              8 min
#   small    Theorem 4 in small cases, Table 3, the numbers of Section 3    2 min
#   ./replay.sh           all of them, one after the other
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../computations"
export PYTHONDONTWRITEBYTECODE=1
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
cxx() { g++ -std=c++20 -O2 -o "$t/$1" "$2"; }
new() { python3 "$here/merged.py"; }
long() {
  (cd power-free; python3 constants.py | tail -1; python3 short_lists.py | tail -1
   for i in 0 1 2 3 4 5; do python3 numeric.py $i; done; python3 structure.py 1 40 | tail -1; python3 stretch.py | tail -1; python3 stretch.py below4 | tail -1)
  (cd large-lists; python3 check_constants.py | tail -1)
}
three() { cxx three power-free/three_letters.cc; "$t/three" | tail -1; }
two() {
  cp -r power-free/two-letters "$t/"; cd "$t/two-letters"
  python3 table.py | tail -1; g++ -O2 -o exactF exactF.cc; python3 test_table.py 20 | tail -1; python3 payers.py | tail -1; cd - >/dev/null
}
four() { cp -r large-lists/four-letters "$t/"; (cd "$t/four-letters" && python3 q4relaxed.py | tail -1); }
squares() { cp -r three-letters "$t/"; (cd "$t/three-letters" && python3 verify.py | tail -1 && python3 independent/verify.py | tail -1); }
small() {
  (cd three-letters/experiments; python3 unique.py | tail -1; python3 tree-obstruction.py | tail -1)
  (cd large-lists; python3 section1_numbers.py | tail -1; python3 figure_numbers.py | tail -1; python3 embedding.py | tail -1)
  cxx ties power-free/ties.cc; cxx slow power-free/slow.cc; cxx beyond power-free/beyond.cc
  "$t/ties" 3 6 2 1 1 5 | tail -1; "$t/ties" 3 6 5 2 0 5 | tail -1; "$t/ties" 2 9 4 1 0 4 | tail -1
  "$t/slow" 5/3 3 8 | tail -1; "$t/beyond" r5/3 3 8 | tail -1
}
[ $# -gt 0 ] || set -- new long three two four squares small
for p in "$@"; do echo "== $p"; $p; done
