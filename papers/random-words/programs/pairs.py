#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 3 of "What does a random word or permutation contain?". Standard library only."""
import os
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, lgamma, log, pi, sqrt


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if a % n and x not in (1, n - 1) and all((x := x * x % n) != n - 1 for _ in range(s - 1)):
            return False
    return True


def det(M, P):
    M, r = [row[:] for row in M], 1
    for i in range(len(M)):
        p = next((p for p in range(i, len(M)) if M[p][i]), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p], r = M[p], M[i], -r
        r, v = r * M[i][i] % P, pow(M[i][i], -1, P)
        for k in range(i + 1, len(M)):
            if M[k][i]:
                g = M[k][i] * v % P
                M[k] = [(a - g * b) % P for a, b in zip(M[k], M[i])]
    return r % P


def f(x, P):
    """The function in Theorem 3.2 modulo P."""
    n, inv = len(x), [pow(a, -1, P) for a in x]

    def elem(ys):
        e = [1]
        for y in ys:
            e = [(a + y * b) % P for a, b in zip(e + [0], [0] + e)]
        return e
    e = elem(inv)
    ej = {v: elem([w for l, w in enumerate(inv) if l != inv.index(v)]) for v in set(inv)}
    p = [sum(factorial(k) * pow(a, k, P) * c for k, c in enumerate(e)) % P for a in x]
    q = [[a * v * sum(factorial(k) * pow(a, k, P) * c for k, c in enumerate(ej[v])) % P for v in inv] for a in x]
    M = [[(p[i] * (i == j) - q[i][j]) % P for j in range(n)] for i in range(n)]
    minors = {}
    for t in range(n):  # equal variables give equal terms
        if x[t] not in minors:
            minors[x[t]] = p[t] * det([[M[i][j] for j in range(n) if j != t] for i in range(n) if i != t], P)
    return sum(inv) * sum(a * minors[a] for a in x) % P


def value(n):
    """A(n) by Theorem 3.2 with one point from each class, Chinese remainders and one additional prime."""
    P, primes, bits = (2 ** 61 // (n + 1)) * (n + 1) + 1, [], log(8 * n, 2) + n * lgamma(n + 1) / log(2)
    while 60 * len(primes) < bits + 60:
        P -= n + 1
        if prime(P):
            primes.append(P)
    x, m, last = 0, 1, None
    for P in primes:
        w = next(w for w in (pow(g, (P - 1) // (n + 1), P) for g in range(2, 99))
                 if all(pow(w, d, P) != 1 for d in range(1, n + 1)))
        total = 0

        def go(c, s):  # sequences c_0,...,c_n with c_0+...+c_i > i for i < n and sum n
            nonlocal total
            if len(c) == n:
                c, ways = c + [n - s], factorial(n)
                for k in c:
                    ways //= factorial(k)
                total += ways * f([pow(w, i, P) for i, k in enumerate(c) for _ in range(k)], P)
                return
            for k in range(max(0, len(c) + 1 - s), n - s + 1):
                go(c + [k], s + k)
        go([], 0)
        r = (total * pow(n + 1, 1 - n, P) + 1) % P
        last = x
        x += m * ((r - x) * pow(m, -1, P) % P)
        m *= P
    assert x == last
    return x


def direct(n):
    @lru_cache(None)
    def go(last, used):
        return 1 + sum(go(j, used | 1 << (last * n + j)) for j in range(n) if not used >> (last * n + j) & 1)
    return 1 + n * go(0, 0)


def falling(n, a):
    return factorial(n) // factorial(n - a)


def weights(n, top, one=Q(1)):
    """h_0, ..., h_top. The numbers h_k / k! are the coefficients of the nth power of the sum of all y^a / ((n)_a a!^2)."""
    h = [one]
    for k in range(1, top + 1):
        total, c = 0, one
        for j in range(1, min(k, n) + 1):
            c = c * (k - j + 1) / ((n - j + 1) * j * j)
            total += c * ((n + 1) * j - k) * h[k - j]
        h.append(total / k)
    return h


def trails(n, s, t, H):
    """The number of trails from s to t that use exactly the arcs outside H."""
    arcs = frozenset(product(range(n), repeat=2)) - H

    def go(v, left):
        if not left:
            return v == t
        return sum(go(j, left - {(v, j)}) for j in range(n) if (v, j) in left)
    return go(s, arcs)


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    table = dict(map(int, line.split()) for line in open(os.path.join(here, "values.txt")))
    assert [direct(n) for n in range(1, 5)] == [table[n] for n in range(1, 5)] == [3, 25, 1885, 3636297]
    assert table[5] == 327094648711 and table[6] == 2131886084545954033
    for n in range(1, 8):
        assert value(n) == table[n]
    print("Theorem 3.2 reproduces the known values for n <= 6 and gives A(7) =", table[7])

    # Section 3.3 for n = 3: all sets H of missing arcs
    n, K = 3, list(product(range(3), repeat=2))
    h = weights(n, n * n)
    for k in range(6):
        words = [[u.count(i) for i in range(n)] for u in product(range(n), repeat=k)]
        term = {tuple(a): Q(1) for a in words if max(a) <= n}
        for a in term:
            for v in a:
                term[a] /= falling(n, v) * factorial(v)
        assert h[k] == sum(term.get(tuple(a), 0) for a in words)
    total = 0
    for k in range(n * n + 1):
        T = 0
        for H in map(frozenset, combinations(K, k)):
            bound = 1
            for v in range(n):
                bound *= factorial(n - sum(i == v for i, _ in H))
            for s, t in K:
                c = trails(n, s, t, H)
                assert c <= bound
                T += c
        assert T <= factorial(n) ** n * (k + 1) * n * h[k]
        total += T
    assert total + 1 == 1885
    print("n = 3: the sums over missing arcs give 1885")

    # (3.6) and (3.7) for all sets of k missing arcs with 2 (k + 1) <= n
    for n in range(4, 9):
        K, h, worst = list(product(range(n), repeat=2)), weights(n, n), 0
        for k in range(n // 2):
            T = 0
            for H in combinations(K, k):
                a, b = [0] * n, [0] * n
                for i, j in H:
                    a[i] += 1
                    b[j] += 1
                d = [i - j for i, j in zip(a, b)]
                if any(d):
                    if sorted(d) != [-1] + [0] * (n - 2) + [1]:
                        continue
                    ends = [(d.index(-1), d.index(1))]
                else:
                    ends = [(t, t) for t in range(n)]
                F = 1
                for i in a:
                    F *= factorial(n - i)
                for s, t in ends:  # the number of trails by (3.2)
                    L = [[(n - a[i]) * (i == j) - ((i, j) not in H) for j in range(n) if j != t] for i in range(n) if i != t]
                    N = Q(det(L, 2 ** 61 - 1) * F)
                    for i in range(n):
                        if i != t:
                            N /= n - a[i]
                    loops = sum(i == j for i, j in H)
                    assert 1 - Q(k * k, n * n) - Q(2 * b[t], n) <= N * n / F <= 1 + Q(2 * loops, n) + Q(6 * k * k, n * n)
                    T += N
            error = abs(T / factorial(n) ** n - (k + 1) * h[k + 1]) / ((Q((k + 1) ** 3, n * n) + Q(k + 1, n)) * h[k + 1])
            worst = max(worst, error)
        assert worst <= 13
        print("(3.6) and (3.7): n = %d, k < %d, constant %.3f" % (n, n // 2, worst))

    # (3.8), the bounds for the sums with third powers and the matchbox sequence, exactly
    for n in range(2, 61):
        h = weights(n, n // 2 + 1)
        q = [Q(2 ** k * comb(2 * n - k, n), comb(2 * n, n)) for k in range(n + 1)] + [0]
        assert sum(q) == Q(4 ** n, comb(2 * n, n))
        assert all((2 * n - k) * (q[k] - q[k + 1]) == k * q[k] for k in range(n + 1))
        for k in range(n // 2 + 1):
            assert abs(2 * n * (h[k] - h[k + 1]) - (k - Q(k * k, 6 * n)) * h[k]) <= 2 * (Q(k, n) + Q(k ** 3, n * n)) * h[k]
    print("(3.8): exact for n <= 60")
    for n in (100, 400, 1600):
        z = float(Q(4 ** n, comb(2 * n, n)))
        h = weights(n, n // 2, 1.0)
        first, second = sum(h) - z, sum(k * v for k, v in enumerate(h)) - 2 * n - z / 3
        law = max(abs(v - (1 - 1 / (4 * n)) ** (k * k)) for k, v in enumerate(h)) * sqrt(n)
        print("n = %d: sum of h_k is z + %.4f, sum of k h_k is 2n + z/3 + %.4f, distance to the limit law %.4f / sqrt(n)" %
              (n, first, second, law))
        assert abs(first) < 2 and abs(second) < 10 and law < 1
    for n in sorted(table):
        r = float(Q(table[n], 2 * n * factorial(n) ** n))
        assert abs(r - 1 - sqrt(pi) / 6 / sqrt(n)) < 1.2 / n
        rest = float(Q(table[n], factorial(n) ** n) - 2 * n - Q(4 ** n, 3 * comb(2 * n, n)))
        assert 0 < rest < 59 / 27
        print("n = %d: ratio %.4f, first order %.4f, second order %.4f, constant term %.4f" %
              (n, r, 1 + sqrt(pi) / 6 / sqrt(n), 1 + sqrt(pi) / 6 / sqrt(n) + 59 / 54 / n, rest))
    print("all checks passed")
