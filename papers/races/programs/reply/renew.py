"""Sandwich win odds using a finite scan from the right, conditional on each ending."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from small import beats
from short import st
from fractions import Fraction as F
from collections import defaultdict

def run(a,b,v):
    # Work in reverse time. Keep longest suffix matching a proper prefix of a reversed target.
    k=len(v)
    ab=(a[::-1],b[::-1])
    proper={st(x[:i]) for x in ab for i in range(1,k)}
    mask=(1<<k)-1
    def trim(x):
        for l in range(min(len(x),k-1),0,-1):
            t=x[-l:]
            if st(t) in proper: return t
        raise ArithmeticError
    states={(trim(v[::-1]),1):1}
    full=0
    total=1
    n=k
    transition={}
    while True:
        yield full,full+sum(states.values()),total
        n+=1
        total*=n
        full*=n
        new=defaultdict(int)
        for (u,m),z in states.items():
            push=((m<<1)&mask)
            order=st(u)
            # At insertion rank x, old ranks >=x move up.
            sorted_u=sorted(u)
            t=transition.get(order)
            if t is None:
                t=[]
                for i in range(1,len(u)+2):
                    w=tuple(y+(y>=i) for y in order)+(i,)
                    t.append((w in ab,len(trim(w))))
                transition[order]=t
            lo=1
            for (hit,l),hi in zip(t,sorted_u+[n]):
                r=push | ((m>>(k-1)) if hit else (m&1))
                if r==mask:
                    full+=z*(hi-lo+1)
                elif r:
                    suffix=u[len(u)+1-l:]
                    for x in range(lo,hi+1):
                        key=tuple(y+(y>=x) for y in suffix)+(x,)
                        new[key,r]+=z
                lo=hi+1
        states=new
        assert full+sum(states.values())<=total

def race_stream(a,b):
    for (p,q,t),(r,s,u) in zip(run(a,b,a),run(a,b,b)):
        assert t==u
        yield r,q,s,p

def prove(a,bs):
    streams={b:race_stream(a,b) for b in bs}
    for d in range(1,81):
        vals={b:next(s) for b,s in streams.items()}
        w=max(vals,key=lambda b:F(vals[b][0],vals[b][1]))
        left={b:s for b,s in streams.items() if b==w or not beats(vals[w],vals[b])}
        streams=left
        if len(left)==1:return w,d-1
    raise ArithmeticError((a, list(streams)))
