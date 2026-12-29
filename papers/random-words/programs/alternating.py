#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 5 of "What does a random word or permutation contain?".

Usage: python3 -I alternating.py          all checks, about five seconds
       python3 -I alternating.py 200 3000 corank frequencies for n=200, 3000 permutations
Vectors over F_2 are Python integers. Bit i is the top site i, bit n+j the bottom site j.
"""
import random, sys
from itertools import permutations
from math import factorial, log2

def matrix(pi):
    """Rows of A(pi), sites 0..n-1: two cycles, the matching, and uv^T+vu^T for the ends."""
    n = len(pi); M = [0]*(2*n)
    def flip(i, j): M[i] ^= 1 << j; M[j] ^= 1 << i
    for i in range(n):
        flip(i, (i+1) % n); flip(n+i, n+(i+1) % n); flip(i, n+pi[i])
    for a in (0, n-1):
        for b in (0, n-1): flip(a, n+b)
    return M

def corank(M):
    basis = {}
    for r in M:
        while r:
            h = r.bit_length()
            if h not in basis: basis[h] = r; break
            r ^= basis[h]
    return len(M)-len(basis)

def solve(M, targets):
    """A basis of the kernel, and for each target t a vector x with Mx=t or None (M symmetric)."""
    N = len(M); piv = {}; ker = []
    for i, r in enumerate(M):
        c = 1 << i
        while r:
            h = r.bit_length()
            if h not in piv: piv[h] = (r, c); break
            r ^= piv[h][0]; c ^= piv[h][1]
        if not r: ker.append(c)
    out = []
    for t in targets:
        c = 0
        while t:
            h = t.bit_length()
            if h not in piv: c = None; break
            t ^= piv[h][0]; c ^= piv[h][1]
        out.append(c)
    return ker, out

def dot(x, y): return (x & y).bit_count() & 1
def apply(M, x): return sum(dot(r, x) << i for i, r in enumerate(M))

def alternating(m):
    last = None
    while m:
        b = (m & -m).bit_length(); m &= m-1
        if last is not None and (b-last) % 2 == 0: return False
        last = b
    return True

def good(pi, sets, family):
    g = 0
    for m in sets:
        t = 0
        while m: t |= 1 << pi[(m & -m).bit_length()-1]; m &= m-1
        g += t in family
    return g

def lemma_matrix():
    found = []
    for n in range(3, 9):
        sets = [m for m in range(1 << n) if alternating(m)]; family = set(sets); odd = 0
        for pi in permutations(range(n)):
            o = good(pi, sets, family) & 1; odd += o
            assert o == (corank(matrix(pi)) > 0)
        found.append(odd)
    assert found == [2, 16, 76, 400, 2560, 22464]
    print("Lemma 5.2: all permutations for n=3..8, odd counts", found,
          [round(o/factorial(n), 3) for n, o in zip(range(3, 9), found)])
    rng = random.Random(1)
    for n in (11, 14):
        sets = [m for m in range(1 << n) if alternating(m)]; family = set(sets)
        for _ in range(60):
            pi = list(range(n)); rng.shuffle(pi)
            assert good(pi, sets, family) & 1 == (corank(matrix(pi)) > 0)
    print("Lemma 5.2: 120 random permutations with n=11 and 14")

def lemma_update():
    rng = random.Random(2); seen = {}
    for _ in range(20000):
        N = rng.choice((4, 5, 6, 7, 8)); r = rng.randint(0, 3); M = [0]*N
        for _ in range(r):          # a sum of r terms gives small ranks
            a, b = rng.getrandbits(N), rng.getrandbits(N)
            for i in range(N):
                if a >> i & 1: M[i] ^= b
                if b >> i & 1: M[i] ^= a
        u, v = rng.randrange(1, 1 << N), rng.randrange(1, 1 << N)
        if u == v: continue
        K, (p, q) = solve(M, [u, v]); D = len(K); assert D == corank(M)
        new = [M[i] ^ (v if u >> i & 1 else 0) ^ (u if v >> i & 1 else 0) for i in range(N)]
        fu, fv = [dot(u, k) for k in K], [dot(v, k) for k in K]
        if any(fu) and any(fv) and fu != fv: case, want = "independent", D-2
        elif not any(fu) and not any(fv):
            assert apply(M, p) == u and apply(M, q) == v
            t = dot(u, q); assert t == dot(p, v); case, want = "zero, theta=%d" % t, D+2*t
        else: case, want = "other", D
        assert corank(new) == want; seen[case] = seen.get(case, 0)+1
    assert len(seen) == 4
    print("Lemma 5.3: random matrices per case", dict(sorted(seen.items())))

def exchange():
    """Equation (1), and the formula for theta(a,c)+theta(a',c)."""
    rng = random.Random(3); used = 0
    for _ in range(400):
        n = rng.choice((20, 31)); pi = list(range(n)); rng.shuffle(pi); M = matrix(pi)
        a, c = rng.sample(range(n), 2); rho = pi[:]; rho[a], rho[c] = rho[c], rho[a]
        u, v = 1 << a | 1 << c, 1 << n+pi[a] | 1 << n+pi[c]
        assert matrix(rho) == [M[i] ^ (v if u >> i & 1 else 0) ^ (u if v >> i & 1 else 0) for i in range(2*n)]
        K, _ = solve(M, [])
        cls = {}
        for i in range(n): cls.setdefault(tuple((k >> i & 1, k >> n+pi[i] & 1) for k in K), []).append(i)
        T = max(cls.values(), key=len)
        if len(T) < 4: continue
        def theta(a, c):
            if a == c: return 0
            u, v = 1 << a | 1 << c, 1 << n+pi[a] | 1 << n+pi[c]
            _, (p, q) = solve(M, [u, v]); return dot(p, v)
        a, b = rng.sample(T, 2)
        _, (x, y) = solve(M, [1 << n+pi[a] | 1 << n+pi[b], 1 << a | 1 << b])
        s = {theta(a, c) ^ theta(b, c) ^ (x >> c & 1) ^ (y >> n+pi[c] & 1) for c in T}
        assert len(s) == 1; used += 1
    print("Section 5.3: 400 transpositions, theta formula in", used, "of them")

def small_sets():
    """The count of edges and vertices for bounded sets, and the reduction to the hulls."""
    rng = random.Random(4); tested = 0
    for _ in range(3000):
        n = rng.choice((12, 15, 18)); pi = list(range(n)); rng.shuffle(pi); inv = [0]*n
        for i, j in enumerate(pi): inv[j] = i
        near = lambda v: ((v+1) % n, (v-1) % n, n+pi[v]) if v < n else (n+(v+1-n) % n, n+(v-1-n) % n, inv[v-n])
        W = set(rng.sample(range(2*n), rng.randint(1, 6)))
        if n == 18:                 # a kernel vector of the adjacency matrix, if there is one, has Z empty
            K, _ = solve([sum(1 << w for w in near(v)) for v in range(2*n)], [])
            if K:
                x = 0
                for k in K: x ^= k*rng.randint(0, 1)
                x = x or K[0]
                W = {i for i in range(2*n) if x >> i & 1}
        # Z is the set of the vertices with an odd number of neighbours in W
        Z = {v for v in range(2*n) if sum(w in W for w in near(v)) % 2}
        N = {v for w in W for v in near(w)} - W
        inside = sum(v in W for w in W for v in near(w))//2
        if not Z & (W | N):
            assert 3*len(W)-inside > len(W)+len(N); tested += 1
        X, Y = {w for w in W if w < n}, {w-n for w in W if w >= n}
        hull = lambda S: S | {i for i in range(n) if ((i+1) % n in S) != ((i-1) % n in S)}
        hx, hy = hull(X), hull(Y)
        for i in hx:
            if i not in Z and n+pi[i] not in Z: assert pi[i] in hy
        for j in hy:
            if n+j not in Z and inv[j] not in Z: assert inv[j] in hx
        def clusters(S): return sum(1 for i in S if (i-1) % n not in S and (i-2) % n not in S)
        if all(clusters(S) or not S for S in (X, Y)):
            gaps = all(any(all((i+d) % n not in S for d in range(3)) for i in range(n)) for S in (X, Y))
            if gaps: assert len(hx)+len(hy) >= len(W)+2*(clusters(X)+clusters(Y))
        assert len(hx) <= 3*len(X) and len(hy) <= 3*len(Y)
    assert tested > 300
    print("Lemma 5.6: hull and cluster inequalities for 3000 sets, edge count for", tested, "sets with Z empty nearby")

def entropy_bound():
    """2H(R|L,B) <= H(B,L+R) for the triples of random periodic words over F_2 and F_4."""
    rng = random.Random(5); H = lambda c: (lambda t: -sum(x/t*log2(x/t) for x in c.values()))(sum(c.values()))
    worst = -9.0
    for _ in range(4000):
        q = rng.choice((2, 4)); n = rng.randint(3, 40); w = rng.choices(range(q), [rng.random()**3 for _ in range(q)], k=n)
        t, lb, p = {}, {}, {}
        for i in range(n):
            l, b, r = w[i-1], w[i], w[(i+1) % n]
            for d, k in ((t, (l, b, r)), (lb, (l, b)), (p, (b, l ^ r))): d[k] = d.get(k, 0)+1
        worst = max(worst, 2*(H(t)-H(lb))-H(p))
    assert worst < 1e-9
    print("Lemma 5.7: 2H(R|L,B)-H(B,L+R) <= 0 for 4000 random words, largest value %.1e" % worst)

def frequencies(n, T, seed=6):
    rng = random.Random(seed); pi = list(range(n)); c = {}
    for _ in range(T): rng.shuffle(pi); d = corank(matrix(pi)); c[d] = c.get(d, 0)+1
    return {d: c[d]/T for d in sorted(c)}

def limit():
    zero = 1.0
    for j in range(1, 60): zero *= 1-2.0**(1-2*j)
    mu = [zero]
    for D in range(0, 40, 2): mu.append(mu[-1]*2.0**(-2*D-1)/((1-2.0**(-D-1))*(1-2.0**(-D-2))))
    assert abs(sum(mu)-1) < 1e-12 and abs(1-zero-0.580577558204892) < 1e-12
    return mu

if __name__ == "__main__":
    mu = limit()
    if len(sys.argv) == 3: print(frequencies(int(sys.argv[1]), int(sys.argv[2]))); sys.exit()
    lemma_matrix(); lemma_update(); exchange(); small_sets(); entropy_bound()
    print("Limit law of the corank 0,2,4:", [round(x, 5) for x in mu[:3]], "and P(odd) -> %.6f" % (1-mu[0]))
    f = frequencies(60, 30000); print("Simulation, n=60, 30000 permutations:", {d: round(x, 4) for d, x in f.items()})
    assert abs(f[0]-mu[0]) < 0.015
    print("PASS")
