"""Small exact overlap counts, including the intervening windows."""
from itertools import combinations
from math import comb

def st(w):
    table = {x:i+1 for i,x in enumerate(sorted(w))}
    return tuple(table[x] for x in w)

def prepend(a,b):
    return (b,) + tuple(x+(x>=b) for x in st(a[:-1]))

def zig(k):
    m=k//2
    return tuple(i//2+1+(m+1)*(i%2) for i in range(k))

def gaps(u,v,j):
    if st(u[j:]) != st(v[:-j]):
        return None
    k=len(u)
    g=[([],[]) for _ in range(k-j+1)]
    for i,x in enumerate(u[:j]):
        g[sum(c<x for c in u[j:])][0].append((x,i))
    for i,x in enumerate(v[-j:]):
        g[sum(c<x for c in v[:-j])][1].append((x,k+i))
    return [(tuple(i for x,i in sorted(a)),tuple(i for x,i in sorted(b))) for a,b in g]

def overlap(u,v,j):
    g=gaps(u,v,j)
    if g is None:
        return 0
    z=1
    for a,b in g:
        z*=comb(len(a)+len(b),len(a))
    return z

def windows(u,v,j):
    k=len(u)
    g=gaps(u,v,j)
    if g is None:
        return
    shared=sorted(range(j,k),key=u.__getitem__)
    w=[0]*(k+j)
    def f(i,start):
        a,b=g[i]
        l=len(a)+len(b)
        for pos in combinations(range(l),len(a)):
            p=q=0
            for t in range(l):
                if t in pos:
                    w[a[p]]=start+t
                    p+=1
                else:
                    w[b[q]]=start+t
                    q+=1
            if i==len(shared):
                yield tuple(w)
            else:
                w[shared[i]]=start+l
                yield from f(i+1,start+l+1)
    yield from f(0,1)

def direct(u,v,j,ab):
    k=len(u)
    return sum(all(st(w[i:i+k]) not in ab for i in range(1,j)) for w in windows(u,v,j))
