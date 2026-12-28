"""Interval comparisons for short lengths. Pure integer arithmetic for screening."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from short import direct, overlap, prepend, zig
from itertools import permutations
from math import factorial, comb
from functools import lru_cache

def comp(a): return tuple(len(a)+1-i for i in a)
def rule(a):
    k=len(a)
    for v in (a,comp(a)):
        if v==tuple(range(2,k+1))+(1,):
            b=prepend(v,k)
        elif k%2 and v==zig(k):
            b=prepend(v,k//2+2)
        else:continue
        return b if v==a else comp(b)
    return a[-1:]+a[:-1]

@lru_cache(None)
def weights(k):
    d=factorial(2*k)
    return [d//factorial(k+j) for j in range(k)]
@lru_cache(maxsize=2000)
def raw(a,b):
    return [0]+[overlap(a,b,j) for j in range(1,len(a))]
def limits(a,b,t):
    # For p_a only. Record all allowed depths for the upper estimate.
    k=len(a)
    w=weights(k)
    x=y=w[0]
    for j in range(1,k):
        if j<=t:
            n=direct(a,a,j,(a,b))+direct(b,a,j,(a,b))
        else:
            n=raw(a,a)[j]+raw(b,a)[j]
        x-=w[j]*n
        if j<=max(t,1): y=min(y,x+2*j*w[0]//factorial(k))
    return max(0,x),y
def race(a,b,t):
    l,u=limits(a,b,t)
    r,s=limits(b,a,t)
    return r,u,s,l
def beats(best,x): return best[0]*x[3]>x[2]*best[1]

def small(k):
    # Complementary starts give the same comparison.
    w=weights(k)
    cases=pruned=compared=directs=0
    survivors={}
    if k<=6:
        starts=permutations(range(1,k+1))
    else:
        starts=[tuple(range(2,k+1))+(1,)]
        if k%2: starts.append(zig(k))
    for a in starts:
        if a>comp(a):continue
        cases+=1
        b=rule(a)
        best=race(a,b,0)
        allc=None
        for t in (0,2):
            # One bound to eliminate all replies without a shift-one overlap.
            x=w[0]-sum(w[j]*n for j,n in enumerate(raw(a,a)))-sum(w[j]*comb(2*j,j) for j in range(2,k))
            if best[0]*x>w[0]*best[1]:
                allc=[prepend(a,i) for i in range(1,k+1)]
                pruned+=1
                break
            if t==0:best=race(a,b,2)
        if allc is None:
            assert k<=7
            allc=permutations(range(1,k+1))
        choices=[]
        for c in allc:
            if c==a or c==b:continue
            compared+=1
            if not beats(best,race(a,c,0)): choices.append(c)
        for t in range(2,k):
            if not choices:break
            best=race(a,b,t)
            directs+=len(choices)
            choices=[c for c in choices if not beats(best,race(a,c,t))]
        if choices:survivors[a]=(b,choices)
    if k<9: print(k,'starts',cases,'fast nonpredecessor',pruned,'pairs',compared,'direct',directs,'refine',len(survivors),sum(len(x) for b,x in survivors.values()),flush=True)
    return survivors
