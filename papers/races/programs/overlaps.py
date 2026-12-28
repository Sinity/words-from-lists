#!/usr/bin/env python3
"""Checks the overlap lemmas of "Races between order patterns" by listing merged orders.

Lemma 1 (gap formula, half bounds), Lemma 2 (shift one, all patterns with k <= 6) and the direct counts
of Section 6 for M and Z with 7 <= k <= 13. Exact integers, standard library only, a few seconds.
"""
from itertools import combinations, permutations
from math import comb, prod


def st(x):
    order = sorted(x)
    return tuple(order.index(v) + 1 for v in x)


def rot(a):
    return a[-1:] + a[:-1]


def pred(a, b):
    """C(b): first entry b, then the order of a_1 ... a_{k-1}."""
    return (b,) + tuple(v + (v >= b) for v in st(a[:-1]))


def co(a):
    return tuple(len(a) + 1 - v for v in a)


def merges(u, v, j):
    """All orders on k+j places with u first and v last, as lists of comparable keys."""
    k = len(u)
    if st(u[j:]) != st(v[:k - j]):
        return
    cut_u, cut_v = sorted(u[j:]), sorted(v[:k - j])
    left, right = [[] for _ in range(k - j + 1)], [[] for _ in range(k - j + 1)]
    for i in range(j):
        left[sum(c < u[i] for c in cut_u)].append((u[i], i))
        right[sum(c < v[k - j + i] for c in cut_v)].append((v[k - j + i], k + i))
    out = [{}]
    for g in range(k - j + 1):
        a, b = [i for _, i in sorted(left[g])], [i for _, i in sorted(right[g])]
        nxt = []
        for chosen in combinations(range(len(a) + len(b)), len(a)):
            it, jt = iter(a), iter(b)
            part = {next(it) if p in chosen else next(jt): (2 * g, p) for p in range(len(a) + len(b))}
            nxt.extend({**o, **part} for o in out)
        out = nxt
    rank = {c: (2 * r + 1, 0) for r, c in enumerate(cut_u)}
    for o in out:
        o.update({i: rank[u[i]] for i in range(j, k)})
        yield [o[i] for i in range(k + j)]


def gaps(u, v, j):
    k = len(u)
    if st(u[j:]) != st(v[:k - j]):
        return 0, None
    cu, cv = sorted(u[j:]), sorted(v[:k - j])
    al = [0] * (k - j + 1)
    be = al[:]
    for i in range(j):
        al[sum(c < u[i] for c in cu)] += 1
        be[sum(c < v[k - j + i] for c in cv)] += 1
    return prod(comb(x + y, x) for x, y in zip(al, be)), al != be


def direct(u, v, j, targets):
    k = len(u)
    return sum(all(st(w[i:i + k]) not in targets for i in range(1, j)) for w in merges(u, v, j))


def M(k):
    return tuple(range(2, k + 1)) + (1,)


def Z(m):
    return tuple(x for i in range(1, m + 1) for x in (i, m + 1 + i)) + (m + 1,)


special = {}
for k in range(3, 14):
    special[k] = {M(k), co(M(k))} | ({Z(k // 2), co(Z(k // 2))} if k % 2 else set())

for k in range(3, 7):
    for a in permutations(range(1, k + 1)):
        r = rot(a)
        mono = a in (tuple(range(1, k + 1)), tuple(range(k, 0, -1)))
        for u, v in ((a, a), (r, r), (a, r), (r, a)):
            for j in range(1, k):
                n, half = gaps(u, v, j)
                got = [st(w) for w in merges(u, v, j)]
                assert len(got) == len(set(got)) == n <= comb(2 * j, j)
                assert all(st(w[:k]) == u and st(w[j:]) == v for w in got)
                assert not n or not half or 2 * n <= comb(2 * j, j)
                if u == v or ((u, v) == (a, r) and j < k - 1):
                    assert 2 * n <= comb(2 * j, j)
        for b in range(1, k + 1):
            assert gaps(pred(a, b), a, 1)[0] == (2 if b == a[-1] else 1)
        preds = {pred(a, b) for b in range(1, k + 1)}
        if k <= 5:
            assert all(gaps(u, a, 1)[0] == 0 for u in permutations(range(1, k + 1)) if u not in preds)
        assert gaps(a, a, 1)[0] == mono
        assert gaps(a, r, 1)[0] + gaps(r, r, 1)[0] == (a in special[k]), (a, k)
    print("Lemmas 1 and 2, all patterns of length", k)

for k in range(7, 14):
    a, best = M(k), pred(M(k), k)
    assert direct(best, a, 2, {a, best}) == 4
    for b in range(1, k):
        c = pred(a, b)
        d = direct(c, a, 2, {a, c})
        assert d == 0 if b == 1 else d <= 3
    assert all(gaps(a, a, j)[0] == 0 for j in (2, 3))
    assert all(gaps(u, best, j)[0] == 0 for u in (a, best) for j in range(1, 5) if k - j >= 3)
    if k % 2:
        m = k // 2
        a, best = Z(m), pred(Z(m), m + 2)
        assert all(gaps(u, best, j)[0] == 0 for u in (a, best) for j in range(1, 5) if k - j >= 3)
        assert gaps(a, a, 3)[0] == 0 and gaps(a, a, 4)[0] == 6
        for b in range(1, k + 1):
            c = pred(a, b)
            assert gaps(c, a, 2)[0] == 0 == gaps(c, a, 4)[0]
            assert direct(a, a, 2, {a, c}) == (0 if b == m + 1 else 2)
            d = direct(c, a, 3, {a, c})
            assert d == 3 if b == m + 2 else d <= 2, (k, b, d)
    print("Direct counts of Section 6 for length", k)
