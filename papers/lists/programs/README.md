# Programs for "Constant lists leave the fewest power-free words"

`merged.py` tests what the merged paper adds. The other programs are in the folders `power-free`, `large-lists` and `three-letters` of
[`computations`](../../../computations/). Their comments still use the numbers of the three earlier papers. The numbers here are:

| Earlier paper | There | Here |
|---|---|---|
| *Power-free words from lists* (`power-free`) | Lemmas 1, 2, 3, 4, 5 | Lemmas 5, 6, 2, 7, 8 |
| | Lemmas 6, 7, 8, 9, 10 | Lemmas 10, 11, 12, 16, 17 |
| | Lemmas 11, 12, 13, 14 | Lemmas 18, 19, 20, 21 |
| | Lemmas 15, 16, 17, 18, 19 | Lemmas 22, 23, 24, 25, 1 |
| | Tables 1, 2, 3, 4, 5, 6, 7, 8 | Tables 4, 5, 6, 7, 8, 1, 2, 3 |
| | Sections 7, 8, 9, 10, 12 | Sections 9, 10, 11, 1, 3 |
| *Square-free words from large lists* (`large-lists`) | Lemmas 2, 3, 4, 5, 6 | Lemmas 2, 5, 6, 7, 13 |
| | Lemmas 7, 8, 9, 10, 11 | Lemmas 14, 3 and 4, 15, 26, 27 |
| | Section 7 | Section 12 |
| *Square-free words from adaptive lists* (`three-letters`) | Sections 1 to 10, 12, 13 | Section 13, Theorem 4, Section 14 |

Which proofs need a program:

| Part of Theorem 1 | Program | Time here |
|---|---|---|
| exponents above 2, long lists (Section 7) | none; `power-free/constants.py` recomputes the constants | seconds |
| squares, q ≥ 5 (Section 8) | none; `large-lists/check_constants.py` recomputes the constants | seconds |
| q = 2, exponents from 4 (Section 9) | none; `power-free/short_lists.py` recomputes the constants | seconds |
| q = 3, exponents from 2⁺ to below 3 (Section 10) | `power-free/three_letters.cc` | 4 min |
| q = 2, exponents from 3⁺ to below 4 (Section 11) | `power-free/two-letters/table.py` | 15 s |
| squares, q = 4 (Section 12) | `large-lists/four-letters/q4relaxed.py` | 50 s, 420 MB |
| squares, q = 3 (Section 13) | `three-letters/verify.py` | 3 min |

The Lean proofs use none of these. `./replay.sh` in this folder runs all of them, the tests of small cases and the second program for squares and
q = 3 (`three-letters/independent/verify.py`), one after the other. `./replay.sh PART...` runs single parts, for example
`./replay.sh new two`; the parts are listed at the top of the file and do not depend on each other. Needs Python 3.10 or later and a
C++20 compiler (g++), nothing else.
