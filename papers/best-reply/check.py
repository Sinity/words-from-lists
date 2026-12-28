"""Finite part of the best-response rule and controls. Run with python3 -IB."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from small import small, comp, rule
from short import st, direct, windows, overlap, prepend, zig
from renew import prove, run
from itertools import permutations
from fractions import Fraction as F
from collections import Counter
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

def word(s):return tuple(map(int,s))
exceptions={word(a):word(b) for a,b in (
    ("132","213"), ("213","321"), ("2341","2134"),
    ("14253","12435"), ("23451","21345"))}

def best(a):
    if a in exceptions:return exceptions[a]
    if comp(a) in exceptions:return comp(exceptions[comp(a)])
    return rule(a)

def controls():
    # Literal orders, all target pairs and shifts for k=3 and 4.
    for k in (3,4):
        ps=list(permutations(range(1,k+1)))
        for j in range(1,k):
            rows=Counter()
            for w in permutations(range(1,k+j+1)):
                t=[st(w[i:i+k]) for i in range(j+1)]
                rows[t[0],t[-1],False]+=1
                if not set(t[1:-1]).intersection((t[0],t[-1])):
                    rows[t[0],t[-1],True]+=1
            for u in ps:
                for v in ps:
                    assert overlap(u,v,j)==rows[u,v,False]
                    assert direct(u,v,j,(u,v))==rows[u,v,True]
    # Compare against a literal scan at all possible scan origins.
    for a,b in ((word('132'),word('213')),(word('2341'),word('2134'))):
        k=len(a)
        n=8
        data=Counter()
        for w in permutations(range(1,n+1)):
            v=st(w[-k:])
            if v not in (a,b): continue
            bits=[]
            for start in range(k):
                i=start
                while i<n-k:
                    i+=k if st(w[i:i+k]) in (a,b) else 1
                bits.append(i==n-k)
            data[v,'full']+=all(bits)
            data[v,'maybe']+=any(bits)
        for v in (a,b):
            r=run(a,b,v)
            for _ in range(n-k+1): l,u,t=next(r)
            assert (l,u,t)==(data[v,'full'],data[v,'maybe'],factorial(n)//factorial(k))
    print("Literal overlap and absorption controls passed")

def tails():
    # Largest bounds used in the proof. Denominator w_1 or w_2 or w_3 as appropriate.
    k=7
    tail=F(210,9*10*11)/(1-F(4,12))
    assert F(3,9)+F(30,9*10)+tail+F(16,5040)<1
    assert F(9,9)+F(40,9*10)+tail+F(16,5040)<2
    k=32
    err=F(8*33*34*35,factorial(32))
    assert F(24,34)/(1-F(4,35))+err<1
    assert F(20,35)+F(245,35*36)/(1-F(4,37))+err<1-F(3,33)
    assert F(6,36)+F(882,36*37)/(1-F(4,38))+err<1
    print("Rational tail comparisons passed")

def main():
    controls()
    tails()
    depth=0
    changes={}
    for k in range(3,32):
        for a,(b,cs) in small(k).items():
            winner,d=prove(a,[b]+cs)
            depth=max(depth,d)
            if winner!=b:changes[a]=winner
            assert winner==best(a)
            assert best(comp(a))==comp(winner)
            print("absorption", ''.join(map(str,a)),''.join(map(str,winner)),d)
    assert changes==exceptions
    print("Verified lengths 3 to 6, exceptional families 7 to 31, maximum extra positions",depth)
    print(sys.version)
if __name__=='__main__':main()
