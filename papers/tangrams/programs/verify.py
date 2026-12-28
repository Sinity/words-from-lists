"""Checks cycles.txt: a division into at most seven pieces for each of the 963 shortest tangrams on four letters (Theorem 4).
Does not use the search that found them. Run: python3 verify.py"""
from pathlib import Path
from collections import Counter


def check():
    if not __debug__:
        raise RuntimeError('enable assertions')
    certified = set()
    for line in Path(__file__).with_name('cycles.txt').read_text().splitlines():
        a, b, *parts = line.split()
        assert 2 <= len(parts) <= 7
        assert sorted(a+b) == list('0123456'[:len(parts)])
        def read(order):
            return ''.join(parts[int(i)] for i in order)
        assert read(a) == read(b) != ''
        w = ''.join(parts)
        assert w not in certified
        certified.add(w)

    # Grow exactly the strings with no nonempty even-inventory factor.
    level = {''}
    cycles = set()
    for length in range(1, 17):
        fresh = set()
        for u in level:
            for c in '0123'[:len(set(u))+1]:
                v = u+c
                for j in range(length-2, -1, -2):
                    if all(x % 2 == 0 for x in Counter(v[j:]).values()):
                        if j == 0:
                            cycles.add(v)
                        break
                else:
                    fresh.add(v)
        level = fresh
        print(length, len(level))
        if length == 15:
            assert len(level) == 238 and '010201030102010' in level
            assert all(len(set(s)) == 4 for s in level)
    assert not level and certified == cycles
    print('minimal factors by length', sorted(Counter(map(len, cycles)).items()))


if __name__ == '__main__':
    check()
