"""Finite premises for the seed theorem, using only Python 3 and exact strings."""
from itertools import product, permutations
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("Run without -O")

A = "012"


def put(w, i, c):
    return w[:i] + c + w[i:]


def brute(w):
    # Literal definition, used also for all seed choices, including the terminal word.
    return all(w[i:i+p] != w[i+p:i+2*p] for i in range(len(w))
               for p in range(1, (len(w)-i)//2+1))


def legal(w, test=brute):
    return [(i, c) for i in range(len(w)+1) for c in A if test(put(w, i, c))]


def greedy(w):
    return next((v for i in range(len(w), -1, -1) for c in A
                 if brute(v := put(w, i, c))), None)


def seed():
    terminal = "2012021012010201202101201"
    assert terminal == "0120102120121012010212012".translate(str.maketrans(A, "201"))
    for s, expected in [("2012", ["21012", "20212", "20102"]),
                        ("20120", ["210120", "202120", "201020", "201210"])]:
        assert brute(s)
        assert [put(s, i, c) for i, c in legal(s) if 0 < i < len(s)] == expected
    trace = []
    for i in range(4, 25):
        w = terminal[:i]
        moves = [c for c in A if brute(w+c)]
        assert greedy(w) == terminal[:i+1] == w+moves[0]
        trace.append("".join(moves))
    assert brute(terminal) and not legal(terminal) and greedy(terminal) is None
    assert [greedy(x) for x in ["", "0", "01", "010"]] == ["0", "01", "010", "0102"]
    print("GKP 11: append choices at lengths 4..24:", " ".join(trace))
    print("At length 25 all 78 trials fail. Empty start reaches 0102 at length 4.")


# Mol and Rampersad, arXiv:2001.11763, section 3, notation abc -> 012.
tr = str.maketrans("abc", A)
P = "abacbcabcbacabacbcabcbabcacbcabcbacabacbcabcbacbc".translate(tr)
Q = "abacbabcacbacabacbcacbacabcbabcabacbcabcb".translate(tr)
S = "acabacbabcacbacabcbacbcabacbabcacbacabcbabcacbaca".translate(tr)
CODES = [tuple(x.split()) for x in (
    "012 021 201r 102 120 210r",
    "012 102r 201 210 120r 021",
    "012 102r 201 021r 120 210r",
)]
V = sorted(set().union(*CODES))
L = "left"


def suffix(x):
    return "right" + x


def relabel(x, w):
    return w.translate(str.maketrans(A, x[:3]))


def squarefree(w):
    # At shift p a run of p equalities is exactly a square.
    for p in range(1, len(w)//2+1):
        run = 0
        for i in range(p, len(w)):
            if w[i] == w[i-p]:
                run += 1
                if run == p:
                    return False
            else:
                run = 0
    return True


def options(x):
    mirrored = x.endswith("r")
    full = relabel(x, Q[::-1] if mirrored else Q)
    j = 29 if mirrored else 38
    short = full[:j] + full[j+1:]
    assert len(full) == 41 and len(short) == 40
    assert not [(i, c) for i, c in legal(full) if 0 < i < 41]
    internal = [(i, c) for i, c in legal(short) if 0 < i < 40]
    assert [i for i, c in internal] == ([15, 24, 29] if mirrored else [35, 38])
    assert put(short, *internal[-1]) == full
    # Alternative viable insertions in short reversed blocks.
    alternatives = [put(short, i, c) for i, c in internal[:-1]] if mirrored else []
    return (full, short, *alternatives)


def family():
    assert (len(P), len(Q), len(S)) == (49, 41, 49)
    assert all(len(set(c)) == len(c) == 6 and c[0] == "012" for c in CODES)
    assert len({c[3] for c in CODES}) == 3
    assert all(2 <= sum(x.endswith("r") for x in c) <= 3 for c in CODES)
    # The right cap always follows an intact block. We overcheck the
    # square-free substitution conditions for arbitrary variants at that site.
    B = {L: (P,)}
    for x in V:
        B[x] = options(x)
        cap = relabel(x, P[::-1] if x.endswith("r") else S)
        B[suffix(x)] = (cap,)
        assert all(i == 0 for i, c in legal(B[x][0] + cap))
    assert all(i == len(P) for i, c in legal(P))
    edges = {(L, "012")} | {(x, suffix(x)) for x in V}
    for path in CODES:
        edges.update(zip(path, path[1:] + ("012",)))
    triples = {(x, y, z) for x, y in edges for a, z in edges if a == y}
    # Theorem 2.3(I), plus the boundary blockers.
    labelled = [(x, s) for x in B for s in B[x]]
    assert len({s for x, s in labelled}) == len(labelled)
    assert all(brute(s) and squarefree(s) for x, s in labelled)
    pairs = count3 = count35 = 0
    for x, y in sorted(edges):
        for a, b in product(B[x], B[y]):
            pairs += 1
            assert squarefree(a+b)
            assert all(not squarefree(a+c+b) for c in A)
            if x in V and y in V and not x.endswith("r") and a == B[x][1]:
                # The only extra internal option in a forward defect conflicts
                # with the following block, including a shortened one.
                count35 += 1
                assert all(not squarefree(put(a+b, 35, c)) for c in A)
    for x, y, z in sorted(triples):
        for a, b, c in product(B[x], B[y], B[z]):
            count3 += 1
            assert squarefree(a+b+c), (x, y, z, a, b, c)
    # Theorem 2.3(II), over *all* triples, without adjacency restrictions.
    # Empty prefix/suffix splits in (iii) already follow from (i).
    for (x, a), (y, b) in product(labelled, repeat=2):
        assert a not in b or (x == y and a == b)
        middle = (a+b)[1:-1]
        for z, c in labelled:
            assert c not in middle
            if z not in (x, y):
                assert not any(a.startswith(c[:k]) and b.endswith(c[k:])
                               for k in range(1, len(c)))
    print("Vertices, source letters, distinct images:", len(V), len(B), len(labelled))
    print("Edges, triples, expanded pairs, expanded triples, extra gap-35 checks:",
          len(edges), len(triples), pairs, count3, count35)
    print("Synchronization pairs and triples:", len(labelled)**2, len(labelled)**3)
    print("All finite premises passed.")


if __name__ == "__main__":
    print(sys.version.split()[0])
    seed()
    family()
