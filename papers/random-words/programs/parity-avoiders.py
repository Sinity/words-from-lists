#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for Section 6 of "What does a random word or permutation contain?" (MO 424040).  Standard library only.

Default run (about 40 seconds):
1. the single-queue recursion against brute force for n <= 8, 321 with both rules and parity-preserving 123;
2. the recursion against OEIS A354208 (terms n = 0..36, copied below);
3. the growth certificates: with pending queue length <= K, exact integers 10^6 T_{j+2} >= m^2 T_j componentwise.
With --full, also recompute the displayed rows for n = 36..44 and compare them with the table of Section 6 (about five minutes).
"""
import itertools, sys
from math import isqrt


def count(n, f):
    """Permutations of [n] avoiding 321 with pi(t) = t + f (mod 2).  State: parities of the unused values below the
    running maximum, increasing, as an int with a leading sentinel bit (1 = empty)."""
    states = {1: 1}
    for t in range(1, n + 1):
        need = (t + f) & 1
        new = {}
        for q, c in states.items():
            L = q.bit_length() - 1
            M = t - 1 + L
            if L and ((q >> (L - 1)) & 1) == need:                 # place the smallest unused value
                q2 = (q & ((1 << (L - 1)) - 1)) | (1 << (L - 1))
                new[q2] = new.get(q2, 0) + c
            j = 0 if ((M + 1) & 1) == need else 1                  # place a new maximum v = M + 1 + j
            qq = q if j == 0 else (q << 1) | ((M + 1) & 1)
            while M + 1 + j <= n:
                new[qq] = new.get(qq, 0) + c
                qq = (((qq << 1) | ((M + 1 + j) & 1)) << 1) | ((M + 2 + j) & 1)
                j += 2
        states = new
    return states.get(1, 0)


def brute(n, f, pattern):
    tot = 0
    for p in itertools.permutations(range(1, n + 1)):
        if any((p[i] - i - 1 - f) % 2 for i in range(n)):
            continue
        if pattern == 321 and any(a > b > c for a, b, c in itertools.combinations(p, 3)):
            continue
        if pattern == 123 and any(a < b < c for a, b, c in itertools.combinations(p, 3)):
            continue
        tot += 1
    return tot


def certificate(K, j):
    """Truncated automaton, f = 0, queue length <= K, no horizon.  Returns the largest m with 10^6 T_{j+2} >= m^2 T_j."""
    cur, T = {1: 1}, {}
    for t in range(1, j + 3):
        need = t & 1
        new = {}
        for q, c in cur.items():
            L = q.bit_length() - 1
            M = t - 1 + L
            if L and ((q >> (L - 1)) & 1) == need:
                q2 = (q & ((1 << (L - 1)) - 1)) | (1 << (L - 1))
                new[q2] = new.get(q2, 0) + c
            jj = 0 if ((M + 1) & 1) == need else 1
            qq = q if jj == 0 else (q << 1) | ((M + 1) & 1)
            while qq.bit_length() - 1 <= K:
                new[qq] = new.get(qq, 0) + c
                qq = (((qq << 1) | ((M + 1 + jj) & 1)) << 1) | ((M + 2 + jj) & 1)
                jj += 2
        cur = new
        if t in (j, j + 2):
            T[t] = cur
    a, b = T[j], T[j + 2]
    m = min(isqrt(10 ** 6 * b.get(q, 0) // c) for q, c in a.items())
    assert all(10 ** 6 * b.get(q, 0) >= m * m * c for q, c in a.items()) and a.get(1, 0) > 0
    return m, len(a)


OEIS = [1, 1, 1, 1, 2, 3, 6, 11, 22, 44, 89, 185, 382, 808, 1702, 3635, 7779, 16736, 36229, 78466, 171238, 373203, 819186,
        1795611, 3958662, 8721086, 19294525, 42691298, 94733886, 210379132, 468084856, 1042703207, 2325575076, 5193931583,
        11609749877, 25986720374, 58203955771]
TABLE = {36: (58203955771, 60583991842), 37: (130530748833, 130530748833), 38: (292894085151, 296657300667),
         39: (657961216022, 657961216022), 40: (1478841803526, 1458703033402), 41: (3327057120576, 3327057120576),
         42: (7489233576618, 7199881546166), 43: (16871758346279, 16871758346279), 44: (38030408176110, 35660280923458)}


def main():
    for n in range(9):
        for f in (0, 1):
            assert count(n, f) == brute(n, f, 321)
        assert count(n, 0 if n % 2 else 1) == brute(n, 0, 123)
    print("recursion equals brute force for n <= 8 (321 with both parity rules, 123 via complement)")
    for n, v in enumerate(OEIS):
        assert count(n, 0) == v
    print("recursion equals OEIS A354208 for n <= 36")
    for K, j in ((16, 80), (20, 100)):
        m, size = certificate(K, j)
        print(f"queue length <= {K}: {size} states at step {j}; 10^6 T_{j + 2} >= {m}^2 T_{j}, growth >= {m / 1000:.3f}")
    if "--full" in sys.argv:
        for n, (a, b) in TABLE.items():
            assert count(n, 0) == a and count(n, 0 if n % 2 else 1) == b, n
            print("table row", n, "confirmed", flush=True)


if __name__ == "__main__":
    main()
