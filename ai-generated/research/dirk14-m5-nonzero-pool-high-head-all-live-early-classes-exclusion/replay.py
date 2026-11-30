#!/usr/bin/env python3
"""Exact independent local profile and integration-by-parts arithmetic."""
from fractions import Fraction as F
from itertools import permutations,combinations

def rank(M):
    M=[list(map(F,row)) for row in M];k=0
    for j in range(len(M[0])):
        piv=next((i for i in range(k,len(M)) if M[i][j]),None)
        if piv is None:continue
        M[k],M[piv]=M[piv],M[k]
        d=M[k][j]
        for i in range(k+1,len(M)):
            s=M[i][j]/d
            M[i]=[a-s*b for a,b in zip(M[i],M[k])]
        k+=1
        if k==len(M):break
    return k

P=F(2)
for kap,v,z,b in (
        (F(1),[-2,1,-1,3],[8,-1,3,3],[F(-1,10),1,F(1,2),F(1,10)]),
        (F(0),[0,2,0,2],[-2,3,1,2],[F(1,3),F(-2,3),F(2,3),1])):
    v,z,b=map(lambda x:list(map(F,x)),(v,z,b))
    assert all(b) and all(z)
    assert [u*(u-P) for u in v]==[kap*t for t in z]
    assert all(sum(x*y for x,y in zip(b,row))==0 for row in (z,[u*t for u,t in zip(v,z)],[t*t for t in z]))
    rows=[[1,u,t] for u,t in zip(v,z)]
    assert all(rank([rows[i] for i in inds])==3 for inds in combinations(range(4),3))
    targets=[[1,0,0],[1,P,0]]
    count=0
    for order in permutations(range(4)):
        p=[rows[i] for i in order];pr=p[::-1]
        simultaneous=lambda bank: [min(k for k in range(1,4) if rank(bank[:k]+[t])==k) for t in targets]
        c=simultaneous(p);r=simultaneous(pr)
        assert (c==[3,3])==(r==[3,3])
        assert (c==[3,3])==(kap!=0 or v[order[0]]!=v[order[1]])
        count+=int(c==[3,3])
    print(f"kappa={kap}: independent triples and two-way simultaneous ordering on {count}/24 cases.")

def prod(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def J(f,x):
    return sum((c*x**(i+1)/(i+1) for i,c in enumerate(f)),F(0))
t=F(1,3);A=F(3,4)
h=prod([0,1],prod([-t,1],[-A,1]));hh=prod(h,h)
p=[i*c/6 for i,c in enumerate(hh)][1:]
assert p[-1]==1 and all(J(p,x)==0 for x in (F(0),t,A))
assert J([0]+p,t)==-J(hh,t)/6<0
print("Independent exact degree-six integration-by-parts check has strict nonzero sign.")
