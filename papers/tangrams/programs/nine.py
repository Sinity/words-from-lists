"""Second check of the nine code words of Theorem 3, without code in common with check.py. Run: python3 nine.py"""
from functools import cache
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError('enable assertions')
source = Path(__file__).with_name('eight.txt')
rows = source.read_text().split()[:9]
assert len(set(rows)) == 9
assert all(len(w) == 200 and set(w) <= set('012345') for w in rows)
windows = {}
short = set()
for x, y in product(rows, repeat=2):
    z = x+y
    for i in range(200):
        windows.setdefault(z[i:i+11], set()).add((x, i))
        odd = set()
        for j in range(i, i+176):
            odd.symmetric_difference_update([z[j]])
            if not odd:
                short.add(z[i:j+1])
bad = {i for labels in windows.values() if len(labels)>1 for x,i in labels}
assert bad == set(range(14)) | {198, 199}
assert len(bad)+16*10 == 176 < 200
assert len(short) == 17440


def possible(s):
    # Find longest repeated prefix at each greedy boundary by binary search.
    lo = 0
    for _ in range(16):
        a, b = lo, len(s)+1
        while b-a > 1:
            mid = (a+b)//2
            t = s[lo:mid]
            if s.find(t) < s.rfind(t):
                a = mid
            else:
                b = mid
        if a == len(s):
            return True
        lo = a
    return False


@cache
def paired(runs, k):
    # A tuple of strings separated by holes. Remove a prefix of the first
    # run and a disjoint copy anywhere, never joining across a hole.
    if not runs:
        return True
    if len(runs) > 2*k:
        return False
    first, *tail = runs
    for size in range(1, len(first)+1):
        block = first[:size]
        rest = [first[size:]] + tail
        if not any(block in part for part in rest):
            break
        for i, part in enumerate(rest):
            j = part.find(block)
            while j >= 0:
                sub = rest[:i]+[part[:j], part[j+size:]]+rest[i+1:]
                if paired(tuple(filter(None, sub)), k-1):
                    return True
                j = part.find(block, j+1)
    return False


assert paired(('012210',), 3) and not paired(('012210',), 2)
assert paired(('012012',), 1) and not paired(('0011',), 1)
cases = sorted(filter(possible, short))
assert len(cases) == 79
for s in cases:
    assert not paired((s,), 8), s
    paired.cache_clear()
print('9 rows, 16 ambiguous offsets, 17440 even factors, 79 survivors, 0 covers')
