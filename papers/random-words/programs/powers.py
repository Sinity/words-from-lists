#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 2 of "What does a random word or permutation contain?" Run: python3 -I powers.py
Exact fractions except for the printed limits. Takes under a minute."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def counts(w):
    """c[k] = number of occurrences of k-th powers in w."""
    n, c = len(w), [0] * (len(w) + 1)
    for i in range(n):
        for a in range(1, (n - i) // 2 + 1):
            k = 1
            while i + (k + 1) * a <= n and w[i + k * a:i + (k + 1) * a] == w[i:i + a]:
                k += 1
                c[k] += 1
    return c


def brute(n, q):
    m, S = [0] * (n + 1), {}
    for w in product(range(q), repeat=n):
        c = counts(w)
        for k in range(2, n + 1):
            m[k] += c[k]
            for l in range(k, n + 1):
                S[k, l] = S.get((k, l), 0) + c[k] * c[l]
    N = q ** n
    return [Q(x, N) for x in m], {(k, l): Q(x, N) - Q(m[k] * m[l], N * N) for (k, l), x in S.items()}


def mean(n, k, q):
    return sum(Q(n - k * a + 1, q ** ((k - 1) * a)) for a in range(1, n // k + 1))


def cov(n, k, l, q):
    """Theorem 2.1, grouped by the displacement d = j - i of the two starting points."""
    s = Q(0)
    for a in range(1, n // k + 1):
        for b in range(1, n // l + 1):
            x, y, r = k * a, l * b, 0
            c = a + b - gcd(a, b)
            for d in range(-y + 1, x):
                e = min(x, d + y) - max(0, d) - c
                if e > 0:
                    places = min(n - x, n - y - d) - max(0, -d) + 1
                    if places > 0:
                        r += places * (q ** e - 1)
            s += Q(r, q ** ((k - 1) * a + (l - 1) * b))
    return s


def limit(k, l, q, A):
    """D_{kl} with periods up to A, exact."""
    s = Q(0)
    for a in range(1, A + 1):
        for b in range(1, A + 1):
            x, y = k * a, l * b
            e = min(x, y) - a - b + gcd(a, b)
            if e > 0:
                r = (abs(x - y) + 1) * (q ** e - 1) + 2 * ((q ** e - q) // (q - 1) - (e - 1))
                s += Q(r, q ** ((k - 1) * a + (l - 1) * b))
    return s


def shift(k, h, q, A):
    """E(O_k | a fixed window reads 1 0^h 1) - E O_k in an infinite word, periods up to A."""
    W, s = [1] + [0] * h + [1], Q(0)
    for a in range(1, A + 1):
        r = 0
        for i in range(-k * a + 1, h + 2):
            x, y = max(i, 0), min(i + k * a, h + 2)
            if y - x > a:
                r += (q ** (y - x - a) if all(W[j] == W[j + a] for j in range(x, y - a)) else 0) - 1
        s += Q(r, q ** ((k - 1) * a))
    return s


def rank(edges, a, b):
    p = list(range(a + b))

    def find(x):
        while p[x] != x:
            x = p[x]
        return x
    r = 0
    for x in range(edges):
        u, v = find(x % a), find(a + x % b)
        if u != v:
            p[u] = v
            r += 1
    return r


if __name__ == "__main__":
    for a in range(1, 25):
        for b in range(1, 25):
            for t in range(a + b + 6):
                assert rank(t, a, b) == min(t, a + b - gcd(a, b))
    print("rank lemma for a, b < 25")
    for q, top in ((2, 11), (3, 7), (4, 5)):
        for n in range(2, top + 1):
            m, S = brute(n, q)
            for k in range(2, n + 1):
                assert m[k] == mean(n, k, q)
                for l in range(k, n + 1):
                    assert S[k, l] == cov(n, k, l, q)
        print("covariances by enumeration, q =", q, "n <=", top)
    _, S = brute(4, 2)
    assert [64 * S[p] for p in ((2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4))] == [60, 40, 18, 32, 12, 7]
    lo = hi = None
    for q in (2, 3):
        for n in range(2, 41):
            for k in range(2, n + 1):
                r = cov(n, k, k, q) / mean(n, k, q)
                assert 1 - Q(1, q ** (k - 1)) <= r <= Q(q + 1, q - 1)
                if q == 2:
                    lo = r if lo is None else min(lo, r)
                    hi = r if hi is None else max(hi, r)
    print("variance over mean, q = 2, n <= 40: between", float(lo), "and", float(hi))
    for q in (2, 3, 4, 5):
        z = Q(q * (q * q + 1), (q * q - 1) ** 2)
        assert abs(limit(2, 2, q, 40) - z) < Q(1, 10 ** 9)
    K = range(2, 8)
    print("limits D_kl for q = 2")
    for k in K:
        print(k, " ".join("%.5f" % limit(k, l, 2, 24) for l in K), " ratio %.5f" % (limit(k, k, 2, 24) * (2 ** (k - 1) - 1)))
    for k in range(2, 6):
        for l in range(k, 6):
            u, v = cov(80, k, l, 2), cov(60, k, l, 2)
            assert abs((u - v) / 20 - limit(k, l, 2, 24)) < Q(1, 10 ** 5)
    print("increments of the covariances agree with the limits")
    for n in range(2, 13):                              # words 0^h 1^(n-h) and 1 0^(h-1) 1^(n-h)
        for h in range(2, n + 1):
            c, d = counts((0,) * h + (1,) * (n - h)), counts((1,) + (0,) * (h - 1) + (1,) * (n - h))
            assert [x - y for x, y in zip(c[2:], d[2:])] == [h // k for k in range(2, n + 1)]
    print("nonsingularity witnesses")
    worst = 0
    for k in range(2, 6):
        e = [shift(k, h, 2, 40) for h in range(30, 44)]
        for i in range(2, len(e)):
            worst = max(worst, abs(e[i] - 2 * e[i - 1] + e[i - 2] - ((30 + i) % k == 0)))
    print("second differences of conditional means, h = 32..43, largest deviation %.1e" % worst)
