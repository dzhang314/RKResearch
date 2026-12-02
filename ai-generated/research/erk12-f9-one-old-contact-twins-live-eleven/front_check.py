"""Independent exact source spaces of the scaled literal F9 block."""
from fractions import Fraction as Q
from physical_live import FWD
from runpy import run_path
from model import ev,I,dot,mul
from trees_live import part_levels,size,den
from functools import lru_cache

A,D,_=run_path(str(FWD))['front']()
d=Q(6,5)
A=[[v*d for v in r]for r in A]
D=[[v/d**j for v in r]for j,r in enumerate(D)]
def pdot(a,b):
    return [dot(p,b)for p in a]
@lru_cache(None)
def phi(t):
    u=[1]*9
    for a in t:
        v=phi(a)
        u=[w*dot(row,v)for w,row in zip(u,A,strict=True)]
    return u
def discr(t):
    s=size(t);h=[Q(0)]*max(s,5)
    h[s-1]=Q(s,den(t))
    for j,x in enumerate(pdot(D,phi(t))):
        h[j]-=x
    return h
K=[Q(0),d*d,-3*d,Q(2)]
H=[K,mul(K,[Q(1),-4/d,4/d**2])]
V=[mul(K,[Q(0)]*j+[Q(1)]) for j in range(4)]
def cat(v,n):return list(v)+[Q(0)]*(n-len(v))
from flint import fmpq_mat
M=lambda V,n:fmpq_mat([[str(x)for x in cat(r,n)]for r in V])
E=[];n0=0
for n,ts in enumerate(part_levels(7),1):
    for t in ts:
        if any(size(a)>5 for a in t):
            continue
        p=discr(t)
        if n<=5:
            assert not any(p);n0+=1
        else:
            E.append(p)
    if n==6:
        assert len(E)==20 and M(E,7).rank()==M(E+H,7).rank()==2
assert n0==17 and len(E)==48 and M(E,7).rank()==M(E+V,7).rank()==4
for x,i in ((Q(0),0),(d,7),(d/2,8)):
    fields=list(zip(*D))
    assert [ev(v,x)for v in fields]==[int(j==i)for j in range(9)]
    assert [ev(I(v),x)for v in fields]==cat(A[i],9)
print('Actual F9: all 17 decoder identities, literal 0,rho/2,rho rows; genuine size-six and combined eligible-seven ranks 2 and 4')
