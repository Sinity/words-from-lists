"""Tests for "Words that avoid tangrams", exact integers and fractions. Python 3.10 or later, no packages.
Run: python3 merged.py [part ...]   Parts: four small cuts trails count layers constants (default: all, about a minute)

four       all words on four letters without tangrams (Theorem 4)
small      two, three and four letters: longest words for each number of cuts (Table 1)
cuts       exact cut numbers of the shortest tangrams on four letters (Theorem 4 and Table 2)
trails     the division in the proof of Lemma 3, carried out on random tangrams
count      Lemma 4 against all short words
layers     the Hamiltonian cycles of Lemma 7 for d = 5 to 9, and the recovery of the choices
constants  the inequalities with explicit numbers in Sections 1, 4 and 5
"""
import sys, random
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product, permutations, combinations
from math import log2, ceil, floor, e
if not __debug__: raise SystemExit("assertions must be enabled")

def even(w): return all(c % 2 == 0 for c in Counter(w).values())

def cuts(w, most=10**9):
    """Least number of cuts that turns w into XX, by building both copies of X from the left; None if > most."""
    n = len(w)
    if not n or not even(w): return None
    def runs(f): return (f & ~(f << 1)).bit_count()
    @lru_cache(None)
    def go(free, over, left):
        # over: what one side has more than the other. The next piece goes to the side that is behind.
        if not free: return over == ""
        if not left or runs(free) > left: return False
        for i in range(n):
            f = 0
            for j in range(i, n):
                if not free >> j & 1: break
                f |= 1 << j
                a = w[i:j+1]
                if over.startswith(a): r = over[len(a):]
                elif a.startswith(over): r = a[len(over):]
                else: break
                if go(free ^ f, r, left-1): return True
        return False
    for p in range(2, min(n, most+1)+1):
        if go((1 << n)-1, "", p): return p-1
    return None

def four():
    level, minimal = [""], []
    sizes = []
    for n in range(1, 17):
        new = []
        for u in level:
            for c in "0123"[:len(set(u))+1]:
                v = u+c
                j = next((j for j in range(n-2, -1, -2) if even(v[j:])), None)
                if j is None: new.append(v)
                elif j == 0: minimal.append(v)
        level = new; sizes.append(len(level))
        if n == 15: last = level
    assert sizes[-1] == 0 and sizes[-2] == 238 and "010201030102010" in last and all(len(set(w)) == 4 for w in last)
    assert len(minimal) == 963
    # the same count as Hamiltonian paths of the 4-cube from a fixed vertex
    def paths(v, seen):
        return 1 if seen == 65535 else sum(paths(v ^ b, seen | 1 << (v ^ b)) for b in (1,2,4,8) if not seen >> (v ^ b) & 1)
    assert paths(0, 1) == 238*24 == 5712
    print("four: words without tangrams, up to renaming, lengths 1 to 16:", sizes)
    return minimal

def cutnumbers():
    t = defaultdict(Counter)
    for w in four(): t[len(w)][cuts(w, 6)] += 1
    assert None not in {c for x in t.values() for c in x}
    print("cuts: exact cut numbers of the 963 shortest tangrams, by length")
    for n in sorted(t): print("  ", n, dict(sorted(t[n].items())))
    print("   all", dict(sorted(sum(t.values(), Counter()).items())))

def small():
    """Words on q letters without tangrams of cut number at most k, letter by letter, up to renaming."""
    @lru_cache(None)
    def bad(w, k): return cuts(w, k) is not None
    def canon(s):
        m = {}
        return "".join(m.setdefault(x, "0123x"[len(m)]) for x in s)
    def run(q, k):                                              # k = 0: no tangram at all
        level, sizes, tops = [""], [], []
        while level:
            tops = level
            level = [u+x for u in level for x in "0123"[:min(q, len(set(u))+1)]
                     if not any(even((u+x)[j:]) and (not k or bad(canon((u+x)[j:]), k)) for j in range(len(u)-1, -1, -2))]
            sizes.append(len(level))
        return sizes[:-1], tops
    for q, k0 in ((2, 1), (3, 3), (4, 6)):
        all_, _ = run(q, 0)
        assert len(all_) == 2**q-1 and run(q, k0)[0] == all_
        print("small:", q, "letters,", k0, "cuts or more: numbers by length", all_)
    for q, top in ((2, 1), (3, 3)):                             # the greatest cut number of a shortest tangram, k_0(q)
        found, level = set(), [""]
        while level:
            ext = [u+x for u in level for x in "0123"[:min(q, len(set(u))+1)]]
            level = [v for v in ext if not any(even(v[j:]) for j in range(len(v)-2, -1, -2))]
            found |= {cuts(v) for v in ext if even(v) and not any(even(v[j:]) for j in range(len(v)-2, 0, -2))}
        assert max(found) == top
    print("small: greatest cut number of a shortest tangram: 1 for two letters, 3 for three")
    s, tops = run(4, 5)
    assert len(s) == 31 and s[15:] == [20]+[16]*15 and s[:13] == all_[:13]
    for w in tops:
        assert w[16:] == w[:15] and all(cuts(canon(w[i:i+16]), 6) == 6 for i in range(16))
        assert {j-i for i in range(31) for j in range(i+2, 32, 2) if even(w[i:j])} == {16}   # each 16-block: a Hamiltonian cycle
    print("small: 4 letters, 5 cuts:", s, tops[0])

def divide(W, q, b, run):
    """The proof of Lemma 3. Returns the two orders of pieces and the bound."""
    n = len(W); M = n//b
    v = [W[b*i:b*i+b] for i in range(M)]
    total = Counter(); arrows = []; single = []
    J = -(-M//run)
    for s in range(0, M, run):
        idx = list(range(s, min(M, s+run)))
        ways = []
        for o in (0, 1):
            pr = [(idx[i], idx[i+1]) for i in range(o, len(idx)-1, 2)]
            used = {x for p in pr for x in p}
            ways.append((pr, [i for i in idx if i not in used]))
            assert len(ways[-1][1]) <= 2
        def ex(pr):
            c = Counter()
            for i, j in pr: c[v[i]] += 1; c[v[j]] -= 1
            return c
        x, y = ex(ways[0][0]), ex(ways[1][0])
        keys = set(x) | set(y)
        assert sum(abs(x[k]+y[k]) for k in keys) <= 2
        diff = {k: x[k]-y[k] for k in keys}                       # twice the vector of the text
        o = 0 if sum(diff[k]*total[k] for k in keys) <= 0 else 1
        for k in keys: total[k] += diff[k]*(1-2*o)
        arrows += ways[o][0]; single += ways[o][1]
    assert sum(x*x for x in total.values()) <= 4*J*run*run
    exc = Counter()
    for i, j in arrows: exc[v[i]] += 1; exc[v[j]] -= 1
    E = sum(map(abs, exc.values()))
    assert E <= J + run*(len(set(v))*J)**.5 + 1e-9
    # trails: from vertices with positive excess first, then closed ones, joined where they touch
    out = defaultdict(list)
    for a in arrows: out[v[a[0]]].append(a)
    comp = {}
    def find(x):
        while comp.setdefault(x, x) != x: x = comp[x]
        return x
    for i, j in arrows: comp[find(v[i])] = find(v[j])
    added = defaultdict(list)
    for c in {find(v[i]) for i, j in arrows}:
        neg = [k for k in exc for _ in range(max(0, -exc[k])) if find(k) == c]
        pos = [k for k in exc for _ in range(max(0, exc[k])) if find(k) == c]
        assert len(neg) == len(pos)
        for x, y in zip(neg, pos): out[x].append((None, x, y))
    trails = []
    for c in {find(v[i]) for i, j in arrows}:
        start = next(v[i] for i, j in arrows if find(v[i]) == c)
        stack, circ = [(start, None)], []
        while stack:                                                 # Hierholzer
            x, a = stack[-1]
            if out[x]:
                y = out[x].pop(); stack.append((y[2] if y[0] is None else v[y[1]], y))
            else: circ.append(stack.pop()[1])
        circ = [a for a in reversed(circ) if a is not None]
        k = next((i for i, a in enumerate(circ) if a[0] is None), None)
        if k is None: trails.append(circ)
        else:
            circ = circ[k:]+circ[:k]; cur = []
            for a in circ[1:]+[(None,)]:
                if a[0] is None:
                    if cur: trails.append(cur)
                    cur = []
                else: cur.append(a)
    assert sorted(a for t in trails for a in t) == sorted(arrows)
    assert len(trails) <= len(set(v)) + E/2
    A, B, loose = [], [], [(b*i, b*i+b) for i in single] + ([(b*M, n)] if b*M < n else [])
    for t in trails:
        assert all(v[x[1]] == v[y[0]] for x, y in zip(t, t[1:]))
        p = [[b*i, b*j+b] for i, j in t]
        loose += [(p[0][0], p[0][0]+b), (p[-1][1]-b, p[-1][1])]
        p[0][0] += b; p[-1][1] -= b
        for i, x in enumerate(p):
            if x[0] < x[1]: (A, B)[i % 2].append(tuple(x))
    where = defaultdict(list)
    for i, j in loose:
        for k in range(i, j): where[W[k]].append((k, k+1))
    for c in where:
        assert len(where[c]) % 2 == 0
        h = len(where[c])//2; A += where[c][:h]; B += where[c][h:]
    pieces = sorted(A+B)
    assert pieces[0][0] == 0 and pieces[-1][1] == n and all(x[1] == y[0] for x, y in zip(pieces, pieces[1:]))
    assert "".join(W[i:j] for i, j in A) == "".join(W[i:j] for i, j in B) != ""
    assert len(pieces) <= M/2 + b*(2*len(set(v))+E+2*J+1)
    return len(pieces)

def trails():
    rnd = random.Random(1); done = 0; best = None
    for _ in range(400):
        q = rnd.choice((2, 3, 4)); n = rnd.choice((200, 1000, 4000))
        W = "".join(rnd.choice("0123"[:q]) for _ in range(n))
        W += "".join(c for c in "0123" if W.count(c) % 2)
        p = divide(W, q, rnd.choice((1, 2, 3, 4)), rnd.choice((1, 2, 3, 8, 50, 10**6))); done += 1
        best = min(best or 9, p/len(W))
    print("trails:", done, "random tangrams divided as in the proof, both sides equal, all bounds hold; best pieces per letter", round(best, 3))

def count():
    for q, top in ((2, 12), (3, 8), (4, 6)):
        for m in range(2, top+1):
            c = Counter(cuts(w) for w in map("".join, product("0123"[:q], repeat=m)))
            c.pop(None, None)
            for k in range(1, m):
                s = sum(x for j, x in c.items() if j <= k)
                assert s*s <= m**(2*k+4) * q**m
                assert m % 2 == 0 or s == 0
    for w in map("".join, product("012", repeat=8)):       # letters one by one always suffice
        assert (cuts(w) is not None) == even(w)
    print("count: Lemma 4 holds for all words tried; every word with even counts is a tangram")

def layers():
    rnd = random.Random(2)
    gray = [i ^ i >> 1 for i in range(32)]
    changes = {i: (gray[i-1] ^ gray[i]).bit_length()-1 for i in range(32)}
    assert [i for i in range(32) if changes[i] == 2] == [4, 12, 20, 28]
    assert [(gray[i-1], gray[i]) for i in (4, 12, 20, 28)] == [(2, 6), (14, 10), (26, 30), (22, 18)]
    for d in range(5, 10):
        N, s = 2**d, 2**d//32
        groups = [[1+i for i in range(d-1) if i % 4 == g] for g in range(4)]    # bit 0 is x
        def label(v):
            bits = [sum(v >> i & 1 for i in g) % 2 for g in groups]
            return bits[0] | bits[1] << 1 | (v & 1) << 2 | bits[2] << 3 | bits[3] << 4
        cls = defaultdict(list)
        for v in range(N): cls[label(v)].append(v)
        assert all(len(cls[l]) == s for l in range(32))
        def matching(i, choose):
            b = changes[i]
            if b == 2: return {v: v ^ 1 for v in cls[gray[i-1]]}
            g = groups[b if b < 2 else b-1]
            left = cls[gray[i-1]]; right = {}
            def aug(v, seen):
                for j in choose(g):
                    u = v ^ 1 << j
                    if u in seen: continue
                    seen.add(u)
                    if u not in right or aug(right[u], seen): right[u] = v; return True
                return False
            for v in left: assert aug(v, set())
            m = {v: u for u, v in right.items()}
            assert set(m) == set(left) and set(m.values()) == set(cls[gray[i]])
            return m
        words = {}
        for trial in range(3 if d in (5, 9) else 20):
            choice = [{i: matching(i, lambda g: rnd.sample(g, len(g))) for i in range(32)} for _ in range(4)]
            adj = defaultdict(set)
            def link(a, b): adj[a].add(b); adj[b].add(a)
            def cut(a, b): adj[a].remove(b); adj[b].remove(a)
            order = []                                         # central cycle uses every x-edge
            for k in range(N//2):
                w = (k ^ k >> 1) << 1
                order += [w, w ^ 1] if k % 2 == 0 else [w ^ 1, w]
            for a, b in zip(order, order[1:]+order[:1]):
                assert (a ^ b).bit_count() == 1; link((0, a), (0, b))
            for L in range(4):
                nxt = {v: u for m in choice[L].values() for v, u in m.items()}
                assert len(nxt) == N == len(set(nxt.values()))
                for v, u in nxt.items(): link((L+1, v), (L+1, u))
                seen = set(); special = gray[(4, 12, 20, 28)[L]-1]
                for v in range(N):
                    if v in seen: continue
                    cyc = [v]
                    while nxt[cyc[-1]] != v: cyc.append(nxt[cyc[-1]])
                    seen |= set(cyc)
                    assert {label(u) for u in cyc} == set(range(32))
                    a = rnd.choice([u for u in cyc if label(u) == special]); b = nxt[a]
                    assert a ^ b == 1
                    cut((L+1, a), (L+1, b)); cut((0, a), (0, b)); link((0, a), (L+1, a)); link((0, b), (L+1, b))
            assert len(adj) == 5*N and all(len(x) == 2 for x in adj.values())
            path = [(0, 0), min(adj[(0, 0)])]
            while True:
                n = next(x for x in adj[path[-1]] if x != path[-2])
                if n == path[0]: break
                path.append(n)
            assert len(path) == 5*N
            word = tuple((a[1] ^ b[1]).bit_length()-1 if a[0] == b[0] else d+max(a[0], b[0])-1 for a, b in zip(path, path[1:]))
            assert all(0 <= x < d+4 for x in word) and len(word) == 5*N-1
            pref = {0}; x = 0
            for c in word: x ^= 1 << c; pref.add(x)
            assert len(pref) == 5*N                            # no tangram
            # recover all free matchings from the word alone
            vs = [0]
            for c in word: vs.append(vs[-1] ^ 1 << c)
            got = [defaultdict(set) for _ in range(4)]
            for a, b in zip(vs, vs[1:]+vs[:1]):
                if a >> d == b >> d and a >> d:
                    L = (a >> d).bit_length()-1; la, lb = label(a & N-1), label(b & N-1)
                    got[L][frozenset((la, lb))].add(frozenset((a & N-1, b & N-1)))
            for L in range(4):
                for i in range(32):
                    if changes[i] != 2:
                        assert got[L][frozenset((gray[i-1], gray[i]))] == {frozenset(x) for x in choice[L][i].items()}
        print("layers: d =", d, "gives Hamiltonian cycles of length", 5*N, "without tangrams, all choices recovered")

def constants():
    # Section 1, explicit bound: for q >= 16 and b = floor(q/(2 log q)): N/b + b q^b + b <= 5 N log q / q
    for q in range(16, 3000):
        b = floor(q/(2*log2(q))+1e-12); assert b >= q/(4*log2(q))-1e-9 and b*log2(q) <= q/2+1e-9 and q*q <= 2**(q//2)*(2 if q % 2 else 1)
        if q < 900: assert Fr(2**q, b)+b*q**b+b <= Fr(5*2**q, q)*Fr(log2(q)*(1-1e-12))
    for i in range(160, 200000, 7):                                # S-4 <= q, from q >= L + log q - loglog q - log 5
        L = i/10; S = L+log2(L)-log2(log2(L))
        assert L+log2(L)-log2(log2(2*L))-log2(5) >= S-4 and 2*L >= S
    # Section 4, small budgets: M = ceil(64 k L)
    for L in [x/8 for x in range(128, 4000)]+[2.0**x for x in range(9, 200)]:
        assert 6+L+log2(L) <= 5*L and 2*5*L <= 64*L/4                   # and k+2 <= 2k
    r = 2**1.25/3; assert r < .8 and 3*r**16/(1-r) < 1
    # Section 5: L >= 2^56
    assert (40-4)/12 >= (40+8)/16 and 4*e < 12 and Fr(4*28, 160) == Fr(7, 10) and 0.05*56 >= 2.8-1e-12
    for x in range(56, 1000):
        L = 2.0**x
        assert log2(160)+log2(L)-log2(x) <= .1*L
    assert Fr(1, 2)+Fr(1, 16)+Fr(22, 800) == Fr(59, 100) and .59*56 <= .65*56-.5
    print("constants: all explicit inequalities hold")

parts = dict(four=four, small=small, cuts=cutnumbers, trails=trails, count=count, layers=layers, constants=constants)
if __name__ == "__main__":
    for a in sys.argv[1:] or [p for p in parts if p != "four"]: parts[a]()
