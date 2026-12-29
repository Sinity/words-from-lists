#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 3 of "What does a random word or permutation contain?". Standard library only."""
import os
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, exp, factorial, lgamma, log, pi, sqrt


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


def integral(n, equal, top):
    """I or J in the proof as the sum of k! n^-k [y^(k-1)] or [y^k], up to k = top. Substitutes 100 y / n for y if n is large."""
    c = [Q(n ** D, falling(n, D) * factorial(D)) for D in range(min(n, top) + 1)] + [0] * 2
    size = top + 1
    num = float if n > 20 else Q
    g = Q(100, n) if n > 20 else 1
    phi = [num(c[D] * g ** D / factorial(D)) for D in range(min(n, top) + 1)]
    psi = [num(c[D + 1] * g ** D / factorial(D)) for D in range(min(n, top) + 1)]
    chi = [num(c[D] * g ** D / factorial(D + 1)) for D in range(min(n, top) + 1)]

    def mul(a, b):
        r = [num(0)] * size
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b[:size - i]):
                    r[i + j] += u * v
        return r

    def power(a, e):
        r = [num(1)]
        while e:
            if e & 1:
                r = mul(r, a)
            a, e = mul(a, a), e >> 1
        return r
    s = power(phi, n) if equal else mul(mul(power(phi, n - 2), psi), chi)
    if n > 20:
        return sum(exp(lgamma(k + 1) - k * log(100)) * s[k - (not equal)] for k in range(not equal, size)) * (1 if equal else 100 / n)
    return sum(factorial(k) * Q(1, n ** k) * s[k - (not equal)] for k in range(not equal, size))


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

    # definitions and bounds of Section 3.3 for n = 3: all sets H of missing arcs
    n, F = 3, Q(factorial(3) ** 3, 3)
    K = list(product(range(n), repeat=2))
    total = 0
    for s, t in ((0, 0), (0, 1)):
        N = W = 0
        for k in range(n * n + 1):
            for H in map(frozenset, combinations(K, k)):
                a = [sum(i == v for i, _ in H) for v in range(n)]
                b = [sum(j == v for _, j in H) for v in range(n)]
                if all(a[i] + (i == s) == b[i] + (i == t) for i in range(n)):
                    w = Q(1)
                    for v in a:
                        w /= falling(n, v)
                    c = trails(n, s, t, H)
                    assert c <= n * F * w
                    N, W = N + c, W + w
        exact = integral(n, s == t, 9)
        assert W <= exact  # matchings with parallel arcs are included in the integral
        total += N * (n if s == t else n * (n - 1))
    assert total + 1 == 1885
    print("n = 3: the sums over missing arcs give 1885")

    # Lemma 3.3 without the case k > n/2: |theta - 1| <= (loops + b_t)/n + 4 k^2/n^2
    for n in (4, 5, 6):
        K, t = list(product(range(n), repeat=2)), n - 1
        worst = 0
        for k in range(n // 2 + 1):
            for H in combinations(K, k):
                L = [[Q(n * (i == j) - 1) for j in range(n - 1)] for i in range(n - 1)]
                out = [0] * n
                for i, j in H:
                    out[i] += 1
                    if i != t:
                        L[i][i] -= 1
                        if j != t:
                            L[i][j] += 1
                P = 2 ** 61 - 1
                tau = det([[int(v) % P for v in row] for row in L], P)
                theta = Q(tau, n ** (n - 2))
                for i in range(n - 1):
                    theta *= Q(n, n - out[i])
                extra = abs(theta - 1) - Q(sum(i == j for i, j in H) + sum(j == t for _, j in H), n)
                if k:
                    worst = max(worst, extra * n * n / k ** 2)
        assert worst <= 4
        print("Lemma 3.3: n = %d, constant %.3f" % (n, worst))

    for n in (100, 400, 1600):
        top = int(9 * sqrt(n))
        i, j = integral(n, False, top), integral(n, True, top)
        print("n = %d: sqrt(n)(2 - I) = %.4f, limit %.4f; J - sqrt(pi n) = %.4f" %
              (n, sqrt(n) * (2 - i), 2 * sqrt(pi) / 3, j - sqrt(pi * n)))
        assert abs(i - 2 + 2 * sqrt(pi) / 3 / sqrt(n)) < 4 / n and abs(j - sqrt(pi * n)) < 1.2
    for n in sorted(table):
        r = float(Q(table[n], 2 * n * factorial(n) ** n))
        assert abs(r - 1 - sqrt(pi) / 6 / sqrt(n)) < 1.2 / n
        print("n = %d: ratio %.4f, first order %.4f, second order %.4f" %
              (n, r, 1 + sqrt(pi) / 6 / sqrt(n), 1 + sqrt(pi) / 6 / sqrt(n) + 59 / 54 / n))
    print("all checks passed")
