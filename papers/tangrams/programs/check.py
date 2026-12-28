"""Checks the nine code words of Theorem 2 in papers/tangrams. Run: python3 check.py

1. Which places i of a code word are not determined by the 11 letters that start there.
2. No factor of two consecutive code words with even letter counts, up to the length
   that is left over, can be divided into at most 8 pairs of equal intervals."""
from pathlib import Path
from itertools import product
from functools import lru_cache

def cover(s, k):
    # All pairs of equal disjoint factors, indexed by right endpoint.
    ends = [[] for _ in s]
    for j in range(len(s)):
        for i in range(j):
            mask = 0
            for r in range(min(i+1, j-i)):
                if s[i-r] != s[j-r]:
                    break
                mask |= (1 << (i-r)) | (1 << (j-r))
                ends[j].append(mask)
    @lru_cache(None)
    def visit(left, budget):
        if not left:
            return True
        if not budget or (left & ~(left << 1)).bit_count() > 2*budget:
            return False
        return any(visit(left ^ pair, budget-1)
                   for pair in ends[left.bit_length()-1] if pair & left == pair)
    ans = visit((1 << len(s))-1, k)
    visit.cache_clear()
    return ans

def check(name, k, window):
    words = Path(__file__).with_name(name).read_text().split()
    q = len(words[0])
    assert len(set(words)) == len(words) >= k+1
    assert all(len(w)==q and set(w)<=set('012345') for w in words)
    labels = {}
    for a,b in product(words, repeat=2):
        for i in range(q):
            labels.setdefault((a+b)[i:i+window], set()).add((a,i))
    bad = sorted({i for group in labels.values() if len(group)>1 for a,i in group})
    bound = len(bad)+2*k*(window-1)
    print(name,len(words),q,bad,bound,flush=True)
    assert bound < q
    even = set()
    for a,b in product(words,repeat=2):
        s = a+b
        by_parity = {0:[0]}
        parity = 0
        for j,c in enumerate(s,1):
            parity ^= 1 << int(c)
            starts = by_parity.setdefault(parity,[])
            for i in starts:
                if j-i <= bound:
                    even.add(s[i:j])
            starts.append(j)
    # Any paired partition has at most 2k pieces. Greedily take
    # longest substrings occurring twice (even overlaps allowed).
    tested = 0
    for s in sorted(even,key=lambda x:(len(x),x)):
        i = 0
        for _ in range(2*k):
            j = i+1
            while j<len(s) and s.find(s[i:j+1]) != s.rfind(s[i:j+1]):
                j += 1
            i = j
            if i == len(s):
                tested += 1
                assert not cover(s,k),s
                break
    print(len(even),tested,'passed',flush=True)

assert __debug__ and cover('012210',3) and not cover('012210',2)
if not __debug__: raise RuntimeError('Assertions required')
check('eight.txt',8,11)
