"""Exact cylinder tests in the original three hidden-state coordinates."""
from fractions import Fraction as Q
from math import lcm
from itertools import product

I=[[1,0,0],[0,1,0],[0,0,1]]
def mul(M,N):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*N)] for row in M]
def det(A):
    return sum(A[0][i]*(A[1][i-2]*A[2][i-1]-A[2][i-2]*A[1][i-1]) for i in range(3))

def matrices(L,K=100000):
    h=Q(1,100)
    x=Q(2,K)**L
    g=Q(1,K-2)
    d=(2*K-2)*g
    v=((1-x)*g-x)/(2**L-x-(1-x)*d)
    u=g+d*v
    assert g<u<2*g and 0<v<u/7
    f=[1,-1,0]
    t=[0,1,-1]
    cols=[[a-u/h,b+v/h] for a,b in zip(f,t)]
    V=[[1-h*(a+b),a,b] for a,b in cols]
    a=[Q(1,3)*(1-(u+v)/h)+z for z in [u/h,0,v/h]]
    W=[a,[h*y+x-Q(1,3) for y,x in zip(a,I[0])],
        [h*y+Q(1,3)-x for y,x in zip(a,I[2])]]
    assert mul(V,W)==I
    A=mul([[a/2,b/K,c/(2*K)] for a,b,c in V],W)
    B=[[Q(1,3)-x for x in row] for row in A]
    assert all(Q(1,4)<3*x<Q(3,4) for row in A for x in row)
    scale=lcm(*(x.denominator for M in [A,B] for row in M for x in row))
    return [[[int(x*scale) for x in r] for r in M] for M in (A,B)]

def check(L,depth):
    A,B=matrices(L)
    assert det(A)!=0 and det(B)==0
    powers=[I,A,mul(A,A)]
    H=[list(map(sum,p)) for p in powers]
    P=[list(map(sum,zip(*p))) for p in powers]
    assert det(H)*det(P)!=0
    # Conditional chance of A after u,w for u empty, A and AA.
    def visit(w,M):
        rows=mul(P,M)
        pa=[sum(r) for r in mul(rows,A)]
        pr=list(map(sum,rows))
        memory=all(y*pr[0]==pa[0]*z for y,z in zip(pa,pr))
        reset=all(x*M[0][0]==r[0]*y for r in M for x,y in zip(r,M[0]))
        assert reset==memory==('B'+'A'*(L-2)+'B' in w),(L,w)
        if len(w)<depth:
            visit(w+'A',mul(M,A))
            visit(w+'B',mul(M,B))
    visit('',I)
    return 2**(depth+1)-1

if __name__=='__main__':
    print(sum(check(l,12) for l in range(3,13)), 'words including repetitions across parameters')
