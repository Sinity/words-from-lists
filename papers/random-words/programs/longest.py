#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 4 of "What does a random word or permutation contain?".

Usage: python3 -I longest.py [insertions|integral|small|simulation]    (default: all, about 20 seconds)
"""
import random, sys
from fractions import Fraction as F
from itertools import permutations
from math import factorial, log, sqrt

def analyse(points):
    """Greatest chain length k, number of chains of length k, and the chain P of Section 4.2."""
    pts = sorted(points); m = len(pts); up, cu = [1]*m, [1]*m; dn, cd = [1]*m, [1]*m
    for i in range(m):
        for j in range(i):
            if pts[j][1] < pts[i][1]:
                if up[j]+1 > up[i]: up[i], cu[i] = up[j]+1, cu[j]
                elif up[j]+1 == up[i]: cu[i] += cu[j]
    for i in range(m-1, -1, -1):
        for j in range(i+1, m):
            if pts[j][1] > pts[i][1]: dn[i] = max(dn[i], dn[j]+1)
    k = max(up); P = [None]*k
    for i in range(m):
        if up[i]+dn[i]-1 == k: P[up[i]-1] = pts[i]        # the last one has the greatest x
    return k, sum(c for u, c in zip(up, cu) if u == k), P

def small():
    want = [1, 3, 10, 46, 264, 1773, 13719, 120770]       # OEIS A167999
    got = [sum(analyse(list(enumerate(s)))[1] for s in permutations(range(n))) for n in range(1, 9)]
    assert got == want
    print("Sums of M_n over all permutations for n=1..8:", got)

def indices(pts, P, s, dl, ep, H):
    """Safe indices, and the good indices whose square contains exactly one point."""
    safe, single = [], []
    count = lambda a, b, c, d: sum(a < x < b and c < y < d for x, y in pts)
    for i in range(1, len(P)-1):
        x, y = P[i]
        if x-P[i-1][0] < dl or P[i+1][1]-y < dl: continue
        if count(x-ep, x, y, y+ep) == 1: single.append(i)
        if (count(x-ep, x, y, y+H) == 0 and count(x-H, x, y, y+ep) == 0
                and (y+H > s or count(x-dl, x-ep, y, y+H)) and (x-H < 0 or count(x-H, x, y+ep, y+dl))): safe.append(i)
    return safe, single

def insertions():
    rng = random.Random(7); tests = several = far = 0
    for _ in range(9000):
        m = rng.randint(10, 90); s = sqrt(m); pts = [(rng.random()*s, rng.random()*s) for _ in range(m)]
        dl = rng.choice((.3, .45, .6)); ep = dl*rng.choice((.05, .2, .45)); H = dl*rng.choice((1.1, 4, 8))
        k, M, P = analyse(pts); safe, single = indices(pts, P, s, dl, ep, H); assert M >= 2**len(single)
        if not safe: continue
        for _ in range(3):
            I = [i for i in safe if rng.random() < .7] or [safe[0]]
            new = [(P[i][0]-ep*rng.random(), P[i][1]+ep*rng.random()) for i in I]
            k2, M2, P2 = analyse(pts+new); _, single2 = indices(pts+new, P2, s, dl, ep, H)
            assert k2 == k and P2 == P and sorted(single2) == sorted(single+I) and M2 >= 2**len(single2)
            tests += 1; several += len(I) > 1
        # without (a)-(d) the statement is false in general
        good = [i for i in range(1, k-1) if P[i][0]-P[i-1][0] >= dl and P[i+1][1]-P[i][1] >= dl and i not in safe]
        for i in good: far += analyse(pts+[(P[i][0]-ep/2, P[i][1]+ep/2)])[0] > k
    assert tests > 5000 and several > 500 and far > 0
    print("Lemma 4.3:", tests, "insertions,", several, "with several points.", far, "insertions at unsafe indices gave a longer chain")

def constants():
    lp = -80.0; ld = lp-log(4); lH = log(320)-ld; le = lp-lH                 # logarithms of p, delta, H, epsilon
    assert le < ld-log(2) and abs(log(4)+ld-lp) < 1e-9 and abs(le+lH-lp) < 1e-9 and abs(ld+lH-log(320)) < 1e-9
    assert log(2)-.75 < 0 and 1-log(4) < 0 and log(2) < .7 and 2-9.3/4 < -.3 and 1/16 > 1/20
    print("Lemma 4.4: constants consistent")

def integral():
    D, lam, w, N = 10**14, F(7, 5), F(1, 32), 384; up = lambda a, b: (a+b-1)//b
    tail_g = up(2**22*D, factorial(21))
    def g(i, j):        # upper bound of D*g(i/32, j/32), where T = (224+5i+10j)/160 and 2a/T = 10j/(224+5i+10j)
        t, u = 224+5*i+10*j, 10*j; term = value = D
        for d in range(1, 21): term = up(term*(2*d-1)*u, t*d*d); value += term
        return up(160*(value+tail_g), t)
    rho = sum((-lam*w)**j/factorial(j) for j in range(11))                     # upper bound of exp(-lam*w)
    q = [(1 if i in (0, N) else 4 if i % 2 else 2)*up(D*rho.numerator**i, rho.denominator**i) for i in range(N+1)]
    G = [[g(i, j) for j in range(N+1)] for i in range(N+1)]
    quad = sum((1 if i == j else 2)*q[i]*q[j]*G[i][j]*G[j][i] for i in range(N+1) for j in range(i+1))*w**2/(9*F(D)**4)
    fourth = 24/lam**2*sum(lam**i/factorial(i)/lam**j*(4/lam)**(4-i-j) for i in range(5) for j in range(5-i))
    assert fourth < 1800
    error = 2*(2*w/(1-rho**2))**2*w**4*1800/180; cut = 2*rho**N/lam**4; total = quad+error+cut
    assert error < F(11, 10**6) and total < F(117143, 10**6) < F(11718, 10**5)
    e = F(656, 1000)-2*lam; assert F(11718, 10**5) < sum(e**j/factorial(j) for j in range(20))   # odd last degree: lower bound
    print("Lemma 4.5: J_{7/5} <= %.9f (quadrature %.9f, error %.2e, cut %.2e), so the exponent is at most %.5f"
          % (total, quad, error, cut, float(2*lam)+log(total)))

def simulation():
    rng = random.Random(8)
    for n, T in ((100, 300), (400, 40)):
        v = [log(analyse([(i, rng.random()) for i in range(n)])[1])/sqrt(n) for _ in range(T)]
        print("Simulation: n=%d, %d permutations, mean of log(M_n)/sqrt(n) = %.3f, least value %.3f" % (n, T, sum(v)/T, min(v)))

if __name__ == "__main__":
    parts = sys.argv[1:] or ["small", "insertions", "constants", "integral", "simulation"]
    for name in parts: globals()[name]()
    print("PASS")
