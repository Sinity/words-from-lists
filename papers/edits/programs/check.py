"""Finite tests for "Deleting and restoring letters in square-free words". Python 3 only, exact arithmetic.
blocks.py contains the finite checks on which Lemmas 4 and 5 rest. This file tests the rest."""
from fractions import Fraction as F
from itertools import combinations, product
import random
import runpy
import pathlib
import sys

if not __debug__:
    raise SystemExit("run without -O")
B = runpy.run_path(str(pathlib.Path(__file__).with_name("blocks.py")))
free, put = B["squarefree"], B["put"]
rng = random.Random(2012)


def square(w):
    """Slow definition, for lists of any letters."""
    return any(w[i:i+p] == w[i+p:i+2*p] for p in range(1, len(w)//2+1) for i in range(len(w)-2*p+1))


def survives(w, k):
    n = len(w)
    return not any(square([w[i] for i in range(n) if i not in d])
                   for j in range(min(k, n)+1) for d in map(set, combinations(range(n), j)))


def rows(w, k):
    """Lemma 1: a pair of rows, found by recursion on places."""
    n = len(w)

    def go(a, b, a0, b0, h):
        # the last places are a and b; a must stay below b0
        if b+1-a0 <= 2*h+k:
            return True
        return any(w[x] == w[y] and go(x, y, a0, b0, h+1)
                   for x in range(a+1, b0) for y in range(b+1, min(n, b+k+2)))
    return any(w[a] == w[b] and go(a, b, a, b, 1) for a in range(n) for b in range(a+1, n))


def canonical(n, q):
    """Words of length n over at most q letters, up to renaming."""
    def go(w, m):
        if len(w) == n:
            yield w
            return
        for x in range(min(m+1, q)):
            yield from go(w+[x], max(m, x+1))
    return go([], 0)


def distances(w):
    """Smallest ratio (distance)/(length) over pairs of equal blocks."""
    best = None
    for i in range(len(w)):
        for j in range(i+1, len(w)):
            m = 0
            while j+m < len(w) and w[i+m] == w[j+m]:
                m += 1
            if m:
                best = min(best or F(j-i, m), F(j-i, m))
    return best


def deletions():
    for k in range(4):
        assert not any(survives(w, k) for w in canonical(k+4, k+2))
        assert survives(list(range(k+2))+[0], k)
    n = 0
    for k, size in ((0, 7), (1, 8), (2, 8), (3, 8)):
        for w in canonical(size, 7):
            if rng.random() > .4:
                continue
            s = survives(w, k)
            assert s == (not rows(w, k))
            d = distances(w)
            if d is None or d > 3*k//2+1:
                assert s
            n += 1
    # the sharp example of Theorem 2
    for k in range(0, 7):
        q, new, w = k//2, iter(range(100, 200)), []
        for copy in (1, 2):
            for i in range(k+1):
                w.append(i)
                if i < k and (i < q) == (copy == 2):
                    w.append(next(new))
        assert len(w) == 3*k+2 and distances(w) == 3*k//2+1 and not survives(w, k)
    print("deletions ok,", n, "words")


def apart():
    """The rule of Lemma 2 with random and with hostile offers."""
    for d in (1, 2, 3, 4):
        for hostile in (False, True):
            w = []
            for _ in range(130):
                def cost(v):
                    total, i = F(0), 0
                    while (i+1)*d < len(v):
                        for p in range((i+1)*d, (i+2)*d):
                            j = 0
                            while p+j < len(v) and v[-1-j] == v[-1-j-p]:
                                j += 1
                            total += sum(F(2)**(e-i) for e in range(j-1))
                        i += 1
                    return total
                pool = list(range(d+3)) if hostile else rng.sample(range(d+6), d+3)
                options = [x for x in pool if x not in w[max(0, len(w)-d+1):]] if d > 1 else pool
                assert len(options) >= 4
                good = [x for x in options if cost(w+[x]) < 1]
                assert good
                w.append(good[0])
            assert distances(w) >= d
    print("Lemma 2 ok")


def prices():
    p = F(9, 5)
    H = {k: F(v, 1000) for k, v in dict(J=303, E=556, D=720, F1=556, F2=775, F3=880, F4=928, F5=1000,
                                        G1=303, G2=541, G3=705).items()}
    new = dict(J=["E"], E=["D", "E"], D=["F4", "D", "E"], F1=["F5"], F2=["F5"]*2, F3=["F5"]*3, F4=["F5"]*4,
               F5=["F5"]*5, G1=["F1"], G2=["F2", "F1"], G3=["F3", "F2", "F1"])
    printed = dict(J=2, E=285, D=59, F1=70, F2=4, F3=8, F4=6, F5=25, G1=2, G2=9, G3=9)
    R = [0, 0, H["G1"], H["G2"], H["G3"]]
    for g, modes in new.items():
        left = 13/p*H[g] + sum(max(0, p**(2-j)*H[m]+(R[j]-H[g])/p) for j, m in enumerate(modes))
        if g == "F5":
            left += p**-3/(1-1/p)
        margin = F(631, 50)*H[g]-left
        assert margin >= F(printed[g], 1000) and margin < F(printed[g]+1, 1000), (g, float(margin))
    assert H["J"]/(p-1) == F(303, 800) < F(38, 100) and H["E"]*p > 1
    assert 256*sum(F(5*h-8, 2**h) for h in range(8, 200)) < 74 < 256*sum(F(5*h-8, 2**h) for h in range(8, 200))+F(1, 10**9)
    print("Table 1 ok")


def symbols(r, shift=0):
    w = "0"
    while 6*len(w) < r:
        w = "".join({"0": "012", "1": "02", "2": "1"}[x] for x in w)
    return [s for x in w for s in B["CODES"][(int(x)+shift) % 3]][:r]


def word(sym, short):
    """The word of Lemma 4 with the short blocks at the indices in short, and the gaps of Lemma 5."""
    w, gaps = B["P"], {}
    for i, x in enumerate(sym):
        full, cut = B["options"](x)[:2]
        if i in short:
            star = x.endswith("r")
            for g in (15, 24, 29) if star else (38,):
                gaps[len(w)+g] = i if g in (29, 38) else None
        w += cut if i in short else full
    return w+B["relabel"](sym[-1], B["P"][::-1] if sym[-1].endswith("r") else B["S"]), gaps


def insertions(w):
    """All (gap, letter) whose result is square-free. w must be square-free."""
    out = []
    for i in range(len(w)+1):
        for c in "012":
            if (i and w[i-1] == c) or (i < len(w) and w[i] == c):
                continue
            v = put(w, i, c)
            if any(v[j:j+p] == v[j+p:j+2*p] for p in range(2, 13) for j in range(max(0, i+1-2*p), min(i, len(v)-2*p)+1)):
                continue
            if free(v):
                out.append((i, c))
    return out


def restore():
    cases = 0
    for r, t in ((1, 0), (2, 1), (5, 2), (7, 6), (9, 4), (12, 7), (13, 5)):
        sym = symbols(r, r % 3)
        Z, _ = word(sym, set())
        assert len(Z) == 98+41*r and free(Z) and not insertions(Z)
        short = set(rng.sample(range(r-1), t))
        w, gaps = word(sym, short)
        assert len(w) == 98+41*r-t
        steps = 0
        while True:
            assert free(w)
            legal = insertions(w)
            assert [i for i, c in legal] == sorted(gaps)
            if not legal:
                break
            assert gaps[legal[-1][0]] == max(short)
            w = put(w, *legal[-1])
            short.discard(max(short))
            again, gaps = word(sym, short)
            assert w == again
            steps += 1
            cases += 1
        assert steps == t and w == Z
    print("restoring ok,", cases, "steps")


def lengths():
    for n in range(1739, 20000):
        r, s = divmod(n-99, 40)
        t = r-1-s
        assert 1 <= t <= r-1 and n == 98+41*r-t
        full, u = divmod(r-1, 6)
        # worst case over all numbers of complete rows with 3 stars, for the three cyclic shifts
        worst = min(max((2*full+a+x[0], 2*full+b+x[1], 2*full+(full-a-b)+x[2]))
                    for a in range(full//3-2, full//3+3) for b in range(full//3-2, full//3+3) if 0 <= a and 0 <= b and a+b <= full
                    for x in ([sum(z.endswith("r") for z in B["CODES"][(d+e) % 3][:u]) for d in range(3)] for e in range(3)))
        assert 18*worst >= 7*(r-1)-12
        assert 45*(t+2*min(t, worst)) >= 2*(n-1711)
        if n >= 3379:
            a, s = divmod(n-98, 81)
            r, t = (2*a, a-s) if s <= 40 else (2*a+1, a+41-s)
            assert n == 98+41*r-t and 0 < t <= r//2 and 81*t >= n-3378
    for row in B["CODES"]:
        assert all(2*sum(x.endswith("r") for x in row[:i]) <= i for i in range(7))
    print("lengths ok")


def dead():
    """Theorem 6 on random square-free words: all sets of failing insertions near the end."""
    tested = 0
    for _ in range(400):
        w = ""
        while len(w) < 60:
            opts = [c for c in "012" if free(w+c)]
            if not opts:
                w = w[:-rng.randrange(1, len(w))]
                continue
            w += rng.choice(opts)
        n = len(w)
        periods = {}
        for i in range(n-14, n+1):
            for c in "012":
                v = put(w, i, c)
                ps = [p for p in range(1, len(v)//2+1)
                      if any(v[j:j+p] == v[j+p:j+2*p] for j in range(len(v)-2*p+1))]
                if ps:
                    periods[i, c] = min(ps)
        for D in range(15):
            for low in range(max(2, D+1), n//2+1):
                m = sum(1 for (i, c), p in periods.items() if n-i <= D and p >= low)
                if m:
                    assert 2*D+2**m*(low-D) <= n+1
                    tested += 1
    print("Theorem 6 ok,", tested, "sets")


if __name__ == "__main__":
    for f in (deletions, apart, prices, restore, lengths, dead):
        f()
        sys.stdout.flush()
