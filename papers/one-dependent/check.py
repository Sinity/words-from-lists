"""Exact finite checks for One-dependent words. Standard library, Python 3.9+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm

if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(zip(*a))


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def apply(a, v):
    return [dot(row, v) for row in a]


def mul(a, b):
    return [apply(transpose(b), row) for row in a]


def total(matrices):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*matrices)]


def rank(a):
    """Eliminate rows by integer cross multiplication."""
    rows = list(a)
    for j in range(len(a[0])):
        pivot = next((r for r in rows if r[j]), None)
        if pivot is None:
            continue
        rows.remove(pivot)
        rows = [[p*pivot[j]-q*r[j] for p, q in zip(r, pivot)] for r in rows]
    return len(a)-len(rows)


def integer_model(pi, matrices):
    n = len(pi)
    d = lcm(*(x.denominator for a in matrices for row in a for x in row),
            *(x.denominator for x in pi))
    p = [int(x*d) for x in pi]
    letters = [[[int(x*d) for x in row] for row in a] for a in matrices]
    assert sum(p) == d and min(p) > 0
    assert min(x for a in letters for row in a for x in row) > 0
    gap = total(letters)
    assert gap == [[x]*n for x in p]
    # Marginalizing the middle observation factors the joint endpoints.
    for a, b in product(letters, repeat=2):
        assert sum(apply(mul(mul(a, gap), b), p)) == sum(apply(a, p))*sum(apply(b, p))
    return p, letters


def contexts(p, letters, order):
    """Explore ordinary matrix products. Rank-one branches stay rank one."""
    layer = {(): identity(len(p))}
    for _ in range(order-1):
        layer = {w+(i,): b for w, a in layer.items()
                 for i, t in enumerate(letters) if rank(b := mul(a, t)) > 1}
    assert layer
    for a in layer.values():
        assert all(rank(mul(a, t)) == 1 for t in letters)
        # Actual observed discrepancy on one-letter extensions.
        v = apply(a, p)
        assert any(sum(apply(left, u))*sum(v) != sum(apply(left, v))*sum(u)
                   for right in letters for u in [apply(a, apply(right, p))]
                   for left in letters)
    return set(layer)


def hankel(p, words):
    # Scaling the words scales rows and columns, preserving rational rank.
    assert rank([[sum(apply(a, apply(b, p))) for b in words]
                 for a in words]) == len(p)


def merged_classes(p, letters):
    n, m = len(p), len(letters)
    count = 0
    for size in range(2, m):
        for subset in combinations(letters, size):
            a = total(subset)
            v = p
            runs = [sum(v)]
            for _ in range(n+2):
                v = apply(a, v)
                runs.append(sum(v))
            assert runs[n]*runs[n+2] != runs[n+1]**2
            count += 1
    assert count == 2**m-m-2
    return count


def two_states():
    t = F(1, 200)
    v = [1, -1]
    pi = [F(1, 2)]*2
    params = [(-2, 4), (-1, -5), (3, 1)]
    letters = [[[(pi[i]+t*s*v[i])*(F(1, 3)+t*c*v[j]) for j in range(2)]
                for i in range(2)] for s, c in params]
    for a, (s, c) in zip(letters, params):
        x = apply(a, pi)
        assert sum(apply(a, x))-sum(x)**2 == 2*t*t*s*c/3
    p, letters = integer_model(pi, letters)
    hankel(p, [identity(2)]+letters)
    assert contexts(p, letters, 1) == {()}
    print("Two states: order 1, rank 2, merged classes", merged_classes(p, letters))


def small():
    p = [5, 4, 3]
    letters = [[[633, 477, 621], [468, 188, 260], [183, 283, 355]],
               [[111, 51, 123], [84, 148, 292], [249, 5, 77]],
               [[216, 432, 216], [216, 432, 216], [144, 288, 144]]]

    def prob(word):
        v = p
        for symbol in reversed(word):
            v = apply(letters["ABC".index(symbol)], v)
        return F(sum(v), 12*2304**len(word))

    assert prob("CBAB")*prob("BA")-prob("CBA")*prob("BAB") == F(529, 1146617856)
    assert [prob(x+x)-prob(x)**2 for x in "ABC"] == [
        F(359, 82944), -F(97, 82944), F(1, 288)]
    p, letters = integer_model([F(x, 12) for x in p],
                               [[[F(x, 2304) for x in row] for row in a] for a in letters])
    assert contexts(p, letters, 3) == {(1, 0)}
    assert all(rank(mul(mul(a, b), c)) == 1 for a, b, c in product(letters, repeat=3))
    hankel(p, [identity(3)]+letters)
    print("Three states: 27 triples, BA only, rank 3, merged classes", merged_classes(p, letters))


def shift(k):
    n = k+1
    p = [F(1, n)]*n
    q = [1+F((i == 0)-(i == k), 20) for i in range(n)]
    w = [[(i == j)-(j == k)-(q[i]-q[k])*p[j] for j in range(n)] for i in range(k)]
    # (e_i^T - ell/n) extracts the w_i coordinate.
    eps = F(1, 50*n)
    def entry(i, j, sign):
        shift_ij = sum(w[r+1][i]*((r == j)-p[j]) for r in range(k-1))
        return (p[i]*q[j]+sign*eps*(w[0][i]*q[j]+shift_ij))/3
    letters = [[[entry(i, j, s) for j in range(n)] for i in range(n)] for s in (1, -1)]
    letters.append([[x*(1-2*y/3) for y in q] for x in p])
    p, letters = integer_model(p, letters)
    powers = [identity(n)]
    for _ in range(k):
        powers.append(mul(powers[-1], letters[0]))
    hankel(p, powers)
    assert contexts(p, letters, k) == set(product(range(2), repeat=k-1))
    # Negative control: the C indicator is iid, so its complement fails the obstruction.
    c = letters[2]
    assert [3*x for x in apply(c, p)] == [x*sum(p) for x in p]
    print(f"Ternary: order {k}, rank {n}, surviving contexts {2**(k-1)}")


def extremal(n):
    """Fixed rational parameters. At n=4 use the rank-two perturbation."""
    ix = range(n)
    pairs = list(combinations(ix, 2))
    m = len(pairs)+n
    rho = F(1, 30*n)
    x = [[(1-rho)/n+rho*(i == j) for j in ix] for i in ix]
    h = [[((i == j)-(1-rho)/n)/rho for j in ix] for i in ix]
    delta = [F(i+1, 30000) if n == 4 else F(0) for i in ix]
    u = [[x[i][j]+delta[i]*(x[1][j]-x[2][j]) for j in ix] for i in ix]
    u.append([sum(row[j] for row in u)/n for j in ix])
    dual = [[h[i][j]-((i == 1)-(i == 2))*sum(delta[r]*h[r][j] for r in ix)
             / (1+delta[1]-delta[2]) for j in ix] for i in ix]
    assert mul(dual, transpose(u[:-1])) == identity(n)
    raw = [1+sum(k == i for k, l in pairs[1:])+F(i+1, 800) for i in ix]+[1]
    weights = [F(v, sum(raw)) for v in raw]
    pi = apply(transpose(u), weights)
    row = [1, -2, 4, 4][:n]
    contrast = [v-dot(row, pi) for v in row]
    matrices = []
    for a, ((i, j), (k, l)) in enumerate(zip(pairs, pairs[1:]), 1):
        y = x[l] if l == k+1 else [p-q for p, q in zip(x[l], x[l-1])]
        f = [1+sum(F(a+r+1, 2000000)*h[r][b] for r in range(j)) for b in ix]
        col = [x[k][r]+F(a, 1000)*y[r] for r in ix]
        matrices.append([[(col[r]*f[b]+F(a+1, 3000000)*y[r]*h[i][b])/m
                          for b in ix] for r in ix])
    correction = mul(dual, total(matrices))+[[0]*n]
    for i, v in enumerate(u):
        c = F(1, n) if i < n else -1
        r = [weights[i]+c*contrast[j]/100000-correction[i][j] for j in ix]
        theta = F(1, 200000) if n == 4 else 0
        matrices.append([[v[b]*r[j]+theta*c*(x[-1][b]-x[-2][b])*h[0][j]
                          for j in ix] for b in ix])
    p, letters = integer_model(pi, matrices)
    assert all(5*abs(m*t-p[i]) < p[i] for a in letters for i in ix for t in a[i])
    assert list(map(rank, letters)) == ([2]*m if n == 4 else [2, 2, 1, 1, 1, 1])
    hankel(p, [identity(n)]+letters)
    order = len(pairs)
    surviving = contexts(p, letters, order)
    assert tuple(reversed(range(order-1))) in surviving
    print(f"Rank {n}: order {order}, letters {m}, merged classes", merged_classes(p, letters))


if __name__ == "__main__":
    two_states()
    small()
    for order in (1, 2, 3, 4, 5):
        shift(order)
    for n in (3, 4):
        extremal(n)
