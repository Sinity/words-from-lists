"""Finite certificates for Rotation at every stopping time. Python 3.9+."""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial


def require(condition, evidence):
    if not condition:
        raise ArithmeticError(evidence)


def order(values):
    ranks = {x: i for i, x in enumerate(sorted(values))}
    return tuple(ranks[x] for x in values)


def rotate(a):
    return a[-1:] + a[:-1]


def boundary_certificate(a):
    """Condition on the absolute ranks of the first k-1 positions."""
    k, b = len(a), rotate(a)
    previous = {}
    for h in range(k, 12):
        current = {}
        for prefix in permutations(range(h), k - 1):
            value = 0
            for x in range(h):
                if x in prefix:
                    continue
                window = prefix + (x,)
                pattern = order(window)
                if h == k:
                    value += (pattern == b) - (pattern == a)
                elif pattern not in (a, b):
                    tail = tuple(y - (y > prefix[0]) for y in window[1:])
                    value += previous[tail]
            current[prefix] = value
        total = sum(current.values())
        if h == k:
            require(total == 0, (a, h, total))
        else:
            require(total > 0, (a, h, total))
            if min(current.values()) >= 0:
                return h
        previous = current
    raise ArithmeticError(("no boundary certificate", a))


def overlap(u, v, j):
    """Count the common linear orders on two windows at shift j."""
    if order(u[j:]) != order(v[:-j]):
        return 0
    left = [sum(y < x for y in u[j:]) for x in u[:j]]
    right = [sum(y < x for y in v[:-j]) for x in v[-j:]]
    product = 1
    for gap in set(left):
        p, q = left.count(gap), right.count(gap)
        product *= comb(p + q, p)
    return product


def main():
    for k in (3, 4):
        horizons = [boundary_certificate(a) for a in permutations(range(k))]
        print(k, len(horizons), "largest certificate horizon", max(horizons))

    r = Fraction(51, 50)
    require(2 * r**4 / factorial(5) <= 1 - 1 / r, "avoidance")
    for k in (5, 6, 7):
        weights = [r**(j-1) * factorial(k+1) / factorial(k+j)
                   for j in range(1, k+1)]
        maximum = Fraction(0)
        for a in permutations(range(k)):
            b = rotate(a)
            counts = [overlap(a, b, j) + overlap(b, b, j) for j in range(1, k)]
            counts.append(2 * comb(2*k, k))
            score = sum(w*c for w, c in zip(weights, counts))
            maximum = max(maximum, score)
        require(maximum < 2, (k, maximum))
        print(k, factorial(k), "largest score", maximum)

    rho = 4*r / 11
    tail = (6*r / 10) * (1/(1-rho) + rho**5/2 + rho**6)
    require(tail < 1, tail)
    print("k >= 8, tail at most", tail)


if __name__ == "__main__":
    main()
