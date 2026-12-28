from functools import cache
from itertools import combinations, permutations
@cache
def forbidden(s):
    d=len(s)//2
    if any(s.count(x)%2 for x in set(s)):return False
    for i in range(d+1):
        a,b=s[i:i+d],s[:i]+s[i+d:]
        if sorted(a)==sorted(b) and d<=6:return True
    # Compare possible concatenations from complementary subsets.
    for p in range(2,min(len(s),7)+1):
        for cuts in combinations(range(1,len(s)),p-1):
            parts=[s[i:j] for i,j in zip((0,)+cuts,cuts+(len(s),))]
            for mask in range(1,1<<p,2):
                u=[x for i,x in enumerate(parts) if mask>>i&1]
                if sum(map(len,u))!=d:continue
                v=[x for i,x in enumerate(parts) if not mask>>i&1]
                if sorted(''.join(u))!=sorted(''.join(v)):continue
                if len(u)>len(v):u,v=v,u
                first={''.join(a) for a in permutations(u)}
                if any(''.join(b) in first for b in permutations(v)):return True
    return False

level=['0']
for n in range(2,34):
    level=[w for s in level for c in '0123'[:int(max(s))+2] for w in [s+c]
           if not any(forbidden(w[-j:]) for j in range(2,n+1,2))]
    print(n,len(level),level[:1],flush=True)
    if not level:break
assert not level
