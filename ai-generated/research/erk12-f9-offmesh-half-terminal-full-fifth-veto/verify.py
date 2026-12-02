"""Independent exact polynomial identities, actual rank and literal path budgets."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import io
import os
import sys
from contextlib import redirect_stdout
from collections import Counter

ROOT=Path(os.getenv('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
# Prefer the public immutable fixture, or the staged neighbor before integration.
F=ROOT/'erk12-f9-offmesh-half-terminal-eleven'
if not F.is_dir():
    F=Path(__file__).resolve().parent.parent/'erk12-f9-offmesh-half-terminal-eleven'
sys.path.insert(0,str(F))
from fixture import fixture
from model import I,mul,ev
from trees import size,part_levels,graft_levels

def horner(a,b):
    a=list(a)
    for j in range(len(a)-1,len(b)-2,-1):
        c=a[j]/b[-1]
        for k,x in enumerate(b):
            a[j-(len(b)-1)+k]-=x*c
    while a and not a[-1]:
        a.pop()
    return a

def gcd(a,b):
    while b:
        a,b=b,horner(a,b)
    return [c/a[-1]for c in a]

p=[Q(0),Q(1),Q(-3),Q(2)]
q=mul(p,[Q(1),Q(-4),Q(4)])
assert I(p)==mul([Q(0),Q(0),Q(1,2)],[Q(1),Q(-2),Q(1)])
assert I(q)==mul(I(p),[Q(1),Q(-8,3),Q(8,3)])
assert all(ev(I(p),Q(t))==ev(I(q),Q(t))==0 for t in (0,1))
assert ev(I(p),Q(1,2))==Q(1,32)
assert ev(I(q),Q(1,2))==Q(1,96)
v=I(q);u=I(p)+[Q(0),Q(0)]
assert [x-y/3 for x,y in zip(v,u,strict=True)]==mul(I(p),[Q(2,3),Q(-8,3),Q(8,3)])
# Explicit monic J5 for positive weight T(1-T).
from model import solve
A=[[Q(1,j+k+2)-Q(1,j+k+3)for j in range(5)]for k in range(5)]
v=[Q(1,k+8)-Q(1,k+7)for k in range(5)]
z=solve(A,v)+[Q(1)]
assert all(sum(x*(Q(1,j+k+2)-Q(1,j+k+3))for j,x in enumerate(z))==0 for k in range(5))
assert z[-1]==1
print('Exact primitive-square difference and Jacobi orthogonality:',','.join(map(str,z)))

D=fixture()
assert len(D['d'])==3 and D['d'][-1] and len(D['G'])==4 and D['G'][-1]
assert gcd(D['d'],D['G'])==[Q(1)]
print('Actual rational order-11 control: gcd(F,G)=1, genuine degree-two/three carriers')

def audit(G):
    inter=Counter()
    bottom=Counter()
    for L in G(12):
        for tree in L:
            ell=0
            t=tree
            while True:
                large=[c for c in t if size(c)>=6]
                assert len(large)<=1
                if not large:
                    if ell:
                        assert ell+size(t)==size(tree)
                        assert 6<=size(t) and ell<=6
                        bottom[size(t),ell]+=1
                    break
                u=large[0]
                m=size(t)-size(u)-1
                if ell:
                    assert ell+m<=size(tree)-7<=5
                    assert ell-1+2+m<=6
                    inter[ell,m]+=1
                ell+=m+1
                t=u
    return sorted(inter.items()),sorted(bottom.items())

P=audit(part_levels)
G=audit(graft_levels)
assert P==G
for n in range(2,6):
    maxsize=12-n
    assert (maxsize-4)+(n-1)==7
    assert P[1] and any(s==maxsize and j==n for (s,j),count in P[1])
assert sum(count for (n,j),count in P[1] if j==6)>0
print('Two independent literal context censuses agree:',sum(a for _,a in P[0]),sum(a for _,a in P[1]))
