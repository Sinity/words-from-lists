#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Exact values of A(n) by Chinese remainders. usage: g++ -O2 -o count count.cpp; python3 values.py first last"""
import math
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))


def value(n):
    bits = math.log2(4 * n) + n * math.lgamma(n + 1) / math.log(2) + 3
    out = subprocess.run([os.path.join(here, "count"), str(n), str(int(bits / 60) + 2)], capture_output=True, text=True)
    residues = [tuple(map(int, line.split()[1:])) for line in out.stdout.splitlines()]
    x, m, last = 0, 1, None
    for p, a in residues:
        last, t = x, (a - x) * pow(m, -1, p) % p
        x, m = x + m * t, m * p
    assert x == last  # the last prime is redundant
    return x


for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    print(n, value(n), flush=True)
