#!/usr/bin/env python3
"""Exact tests of what the merged paper adds: python3 merged.py [PART ...]
(under a minute for all parts, Python 3.10+; parts: 2 3 4 6 equality constants).

A class is given by c(1), c(2), ...: forbidden is a word whose last c(p) letters equal the letters p places earlier.
The minimum over all adaptive lists is computed by recursion: at each vertex the q cheapest letters are offered,
old letters each once, and letters not used so far, which are equivalent, as often as needed.
"""
import itertools, random, sys
from fractions import Fraction as Fr
from functools import lru_cache
from math import ceil, floor

sys.setrecursionlimit(10000)


def cls(beta, plus):
    al = Fr(beta) - 1
    return tuple(floor(al * p) + 1 if plus else ceil(al * p) for p in range(1, 40))


NAMES = {"2": cls(2, 0), "2+": cls(2, 1), "7/3": cls(Fr(7, 3), 0), "5/2+": cls(Fr(5, 2), 1), "3": cls(3, 0), "3+": cls(3, 1),
         "7/2": cls(Fr(7, 2), 0), "4": cls(4, 0), "5": cls(5, 0)}


def ends_bad(w, c):
    n = len(w)
    for p in range(1, n):
        if p + c[p - 1] > n:
            break
        if all(w[n - 1 - i] == w[n - 1 - i - p] for i in range(c[p - 1])):
            return True
    return False


def good(w, c):
    return not any(ends_bad(w[:i], c) for i in range(1, len(w) + 1))


def canon(w):
    m = {}
    return tuple(m.setdefault(x, len(m)) for x in w)


@lru_cache(None)
def F(u, k, q, c):
    """good continuations of u by k letters over q letters that contain those of u"""
    if ends_bad(u, c):
        return 0
    if k == 0:
        return 1
    d = len(set(u))
    return sum(F(u + (y,), k - 1, q, c) for y in range(d)) + (q - d) * (F(u + (d,), k - 1, q, c) if d < q else 0)


@lru_cache(None)
def A(u, k, q, c):
    """least number of good continuations over all adaptive lists of q letters"""
    if ends_bad(u, c):
        return 0
    if k == 0:
        return 1
    d = len(set(u))
    vals = [A(u + (y,), k - 1, q, c) for y in range(d)] + [A(u + (d,), k - 1, q, c)] * q
    return sum(sorted(vals)[:q])


def words(n, d):
    """canonical words of length n with at most d letters"""
    out = [()]
    for _ in range(n):
        out = [w + (y,) for w in out for y in range(min(d, len(set(w)) + 1))]
    return out


def theorem2():
    cases = [("2", 3, 9), ("2", 4, 7), ("2+", 3, 8), ("7/3", 3, 8), ("5/2+", 3, 8), ("3", 3, 8), ("3+", 2, 10), ("7/2", 2, 10), ("4", 2, 10), ("5", 2, 10)]
    checks = 0
    for name, q, n in cases:
        c = NAMES[name]
        for m in range(n + 1):
            for u in words(m, q):
                if not good(u, c):
                    continue
                k = n - m
                assert A(u, k, q, c) == F(u, k, q, c), (name, q, u, k)
                checks += 1
                if m and k:
                    old = max(F(u + (y,), k - 1, q, c) for y in range(len(set(u))))
                    new = A(u + (len(set(u)),), k - 1, q, c)
                    assert new >= old, (name, q, u, k)
                    checks += 1
    return checks


def theorem3():
    checks = tight = 0
    for name, q, n in [("2", 3, 9), ("2", 4, 7), ("2+", 3, 8), ("5/2+", 3, 8), ("3", 3, 8), ("3+", 2, 10), ("7/2", 2, 10), ("4", 2, 10), ("5", 2, 10)]:
        c = NAMES[name]
        kap = c[0]
        for m in range(kap + 1, n + 1):
            T = F((), m, q, c)
            for s in range(kap, m):
                alph = range(q)
                pre = [u for u in itertools.product(alph, repeat=s) if good(u, c)]
                R = sum(F(canon(u), m - s, q, c) for u in pre if len(set(u[s - kap:])) == 1)
                assert R > 0
                for r in range(1, q + 1):
                    # B = {0..q-1}; the letters 0..r-1 are missing in L, r new ones replace them; then the worst adaptive lists
                    total = sum(sum(A(canon(u + (y,)), m - s - 1, q, c) for y in range(r, q)) + r * A(canon(u + (q,)), m - s - 1, q, c) for u in pre)
                    lhs, rhs = q * (q - 1) * total, q * (q - 1) * T + r * R
                    assert lhs >= rhs, (name, q, m, s, r)
                    if m == kap + 1:
                        assert lhs == rhs
                        tight += 1
                    checks += 1
    return checks, tight


def thue(n):
    return tuple(bin(i).count("1") % 2 for i in range(n))


def stretched():
    """the words in the proof of Theorem 4"""
    checks = 0
    t = thue(4000)
    vtm = tuple(t[i + 1] - t[i] + 1 for i in range(3999))
    for name in ("2", "2+", "7/3", "5/2+", "3", "3+", "7/2", "4", "5"):
        c = NAMES[name]
        kap = c[0]
        for start in range(0, 60, 7):
            w = vtm[start:start + 22]
            for i in range(len(w)):
                assert good(w[:i] + (w[i],) * kap + w[i + 1:], c), (name, start, i)
                checks += 1
        if kap >= 3:
            for i in range(20, 120):
                if t[i] == t[i + 1]:
                    v = t[i - 18:i] + (t[i],) * kap + t[i + 2:i + 20]
                    assert good(v, c), (name, i)
                    checks += 1
    # sequences that are not exponents: c(1) = 2, 3, 4 and steps 1, 2, 3 at random
    rnd = random.Random(1)
    for _ in range(60):
        c = [rnd.choice((2, 3, 4))]
        while len(c) < 60:
            c.append(c[-1] + rnd.choice((1, 1, 2, 3)))
        w = vtm[(s := rnd.randrange(500)):s + 20]
        i = rnd.randrange(20)
        assert good(w[:i] + (w[i],) * c[0] + w[i + 1:], tuple(c))
        checks += 1
    return checks


def circle_good(w, c):
    n = len(w)
    return all(good((w + w)[i:i + n], c) for i in range(n))


def circles():
    """lists of q+1 letters revealed one at a time around a circle: exact minimum against (q+1) T_q(n-1)"""
    rows = []
    for name, q, top in [("2", 3, 7), ("3", 3, 6), ("2+", 3, 6), ("3+", 2, 8), ("4", 2, 8)]:
        c = NAMES[name]
        for n in range(3, top + 1):
            @lru_cache(None)
            def low(u):
                if ends_bad(u, c):
                    return 0
                if len(u) == n:
                    return int(circle_good(u, c))
                d = len(set(u))
                return sum(sorted([low(u + (y,)) for y in range(d)] + [low(u + (d,))] * (q + 1))[:q + 1])
            m, b = low(()), (q + 1) * F((), n - 1, q, c)
            assert m >= b > 0, (name, q, n, m, b)
            rows.append((name, q, n, m, b))
    d = {r[:3]: r[3:] for r in rows}
    assert d["2", 3, 6][0] == 360 and d["2", 3, 3] == (24, 24)
    equal = sum(circle_good(w, NAMES["2"]) for w in itertools.product(range(4), repeat=6))
    assert equal == 408
    return len(rows)


def graphs():
    """random lists on small graphs that become paths after k vertices are deleted"""
    rnd = random.Random(7)
    checks = 0
    # (vertices, edges, deleted vertices, vertices of the remaining paths)
    cyc = [(i, (i + 1) % 6) for i in range(6)]
    data = [(6, cyc + [(0, 3)], [0], [5]),                                             # a cycle with a chord
            (6, [(i, i + 1) for i in range(4)] + [(5, i) for i in (0, 2, 3)], [5], [5]),  # a path and one more vertex
            (6, [(0, i) for i in range(2, 6)] + [(1, i) for i in range(2, 6)] + [(2, 3), (4, 5)], [0, 1], [2, 2])]
    for name, q in (("2", 3), ("2+", 3), ("3+", 2)):
        c = NAMES[name]
        for n, edges, dele, parts in data:
            adj = {v: [b for a, b in edges if a == v] + [a for a, b in edges if b == v] for v in range(n)}
            paths = []

            def walk(p):
                paths.append(p)
                for v in adj[p[-1]]:
                    if v not in p:
                        walk(p + (v,))
            for v in range(n):
                walk((v,))
            k = len(dele)
            bound = 1
            for i in range(k):
                bound *= q + k - i
            for m in parts:
                bound *= F((), m, q, c)
            longest = [p for p in paths if len(p) >= 2]
            for _ in range(4):
                lists = [rnd.sample(range(q + k + 2), q + k) for _ in range(n)]
                cnt = sum(all(not ends_bad(tuple(f[v] for v in p), c) for p in longest) for f in itertools.product(*lists))
                assert cnt >= bound > 0, (name, edges, cnt, bound)
                checks += 1
    return checks


def adaptive_equality():
    """all letters of the word are offered again, with other letters at random: always T_q(n)"""
    rnd = random.Random(3)
    checks = 0
    for name, q, n in [("2", 3, 8), ("2+", 3, 7), ("3", 3, 7), ("3+", 2, 9), ("2", 4, 6)]:
        c = NAMES[name]
        for _ in range(5):
            def count(u, k):
                if ends_bad(u, c):
                    return 0
                if k == 0:
                    return 1
                own = sorted(set(u))
                rest = [x for x in range(12) if x not in own]
                return sum(count(u + (y,), k - 1) for y in own + rnd.sample(rest, q - len(own)))
            assert count((), n) == F((), n, q, c)
            checks += 1
    c = NAMES["3"]
    other = sum(good((a, b, d), c) for a in range(3) for b in ((0, 1, 3) if a == 0 else (0, 1, 2)) for d in range(3))
    assert other == F((), 3, 3, c) == 24
    return checks + 1


def constants():
    """the table and the lemmas of Section 6; every inequality at the least q, kappa and mu"""
    for q, kap, mu, bound in [(5, 1, 1, Fr(18, 100)), (4, 2, 1, Fr(3710, 10000)), (3, 2, 2, Fr(6198, 10000))]:
        qb = q - 1 if kap == 1 else q
        lam = Fr(2, 5) if q == 3 else 1 / (qb - Fr(2, 5))
        b = 1 / lam
        loss = 1 / (b - 1) if mu == 1 else (1 / b) / (1 - 1 / b ** 2)
        assert qb - loss >= b and lam <= (Fr(2, 5) if q == 3 else Fr(5, 18))
        rho = qb * lam ** (mu + 1)
        g = 1 / ((1 - lam ** mu) * (1 - rho))
        assert (rho, g) == ((Fr(24, 125), Fr(3125, 2121)) if q == 3 else (Fr(25, 81), Fr(729, 364)))
        A_ = lam ** (kap + mu) * g
        assert A_ <= {5: Fr(1546, 10000), 4: Fr(430, 10000), 3: Fr(378, 10000)}[q]
        e0 = 2 if kap == 1 else 3
        assert 1 - A_ - lam ** e0 / (1 - lam) - lam ** mu * g >= bound
        if kap == 1:
            assert qb * lam <= Fr(10, 9) == rho / lam
    # the growth lemma, the lower bound and the lemma on a letter of S, on exact counts
    checks = 0
    for name, q, top in [("2", 5, 6), ("2+", 4, 6), ("3", 4, 6), ("3", 3, 8), ("7/2", 3, 8)]:
        c = NAMES[name]
        kap = c[0]
        mu = min(c[i + 1] - c[i] for i in range(20))
        qb = q - 1 if kap == 1 else q
        lam = Fr(2, 5) if q == 3 else 1 / (qb - Fr(2, 5))
        rho = qb * lam ** (mu + 1)
        g = 1 / ((1 - lam ** mu) * (1 - rho))
        A_ = lam ** (kap + mu) * g
        tau = lambda e: lam ** e / (1 - lam)
        W = [F((0,), k, q, c) for k in range(top + 1)]
        assert all(W[k - i] <= lam ** i * W[k] for k in range(top + 1) for i in range(k + 1))
        for m in range(1, 6):
            for h in words(m, q):
                if not good(h, c):
                    continue
                cost = A_
                for P in range(1, m):
                    d = 0
                    while d + P < m and h[-1 - d] == h[-1 - d - P]:
                        d += 1
                    if d:
                        e = c[P - 1] - d
                        cost += Fr(1, q - 1) if kap == 1 and e == 1 else lam ** e
                for k in range(top + 1):
                    assert F(h, k, q, c) >= (1 - cost) * W[k]
                    checks += 1
                if len(set(h)) <= q - 1:
                    o = len(set(h))
                    for y in range(o):
                        r = h[::-1].index(y)
                        for k in range(top + 1):
                            gap = F(h + (o,), k, q, c) - F(h + (y,), k, q, c)
                            assert gap >= 0
                            if k >= c[r]:
                                assert gap >= (1 - A_ - tau(2 if kap == 1 else 3) - lam ** mu * g) * W[k - c[r]]
                            checks += 1
    return checks


PARTS = {
    "2": lambda: "Theorem 2: %d comparisons with the exact adaptive minimum" % theorem2(),
    "3": lambda: "Theorem 3: %d comparisons, %d equalities for n = kappa + 1" % theorem3(),
    "4": lambda: "Theorem 4: %d stretched words are good" % stretched(),
    "6": lambda: "Theorem 6: %d circles with lists revealed one at a time, %d graphs with random lists" % (circles(), graphs()),
    "equality": lambda: "Adaptive equality: %d rules" % adaptive_equality(),
    "constants": lambda: "Section 6: %d comparisons with exact counts" % constants(),
}

if __name__ == "__main__":
    for part in sys.argv[1:] or PARTS:
        print(PARTS[part](), flush=True)
