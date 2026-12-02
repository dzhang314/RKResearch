"""Actual rank-three literal forward source, scaled to the matched fold."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from flint import fmpq_mat
from pathlib import Path
from hashlib import sha256
import os
import json
from after3_util import dot,ev
Z,O=F(0),F(1)

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def density(t):return size(t)*prod(map(density,t))
@lru_cache(None)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def graft(t):
    return frozenset([tuple(sorted(t+((),)))]+[
        tuple(sorted(t[:i]+(q,)+t[i+1:]))for i,w in enumerate(t)for q in graft(w)])
def gather(n):
    T={()}
    for k in range(1,n+1):
        yield T
        T={s for t in T for s in graft(t)}
def parts(n):
    pool=[]
    for k in range(1,n+1):
        def recurse(i,n,pre):
            if n==0:yield pre
            else:
                for j in range(i,len(pool)):
                    r=pool[j]; s=size(r)
                    if s>n:break
                    yield from recurse(j,n-s,pre+(r,))
        nexts={tuple(sorted(t))for t in recurse(0,k-1,())}
        yield nexts
        pool+=sorted(nexts)
def M(X):return fmpq_mat([[str(a)for a in r]for r in X])
def forward(r=F(2,3)):
    R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
    source=R/'erk11-fourteen-joint-positive-shifts'/'opening.json'
    assert sha256(source.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
    b=json.loads(source.read_text()); theta=F(8,3)
    def read(v):
        p,q=v
        c=lambda u:sum((F(z)*theta**i for i,z in enumerate(u)),Z)
        d=c(q);assert d
        return c(p)/d
    A=[[r*read(t)/theta for t in row]for row in b['A']]
    D=[[read(t)*(theta/r)**i for t in row]for i,row in enumerate(b['Pi'])]
    assert [ev(col,Z,Z)for col in zip(*D)]==[O]+[Z]*7
    assert [ev(col,r,Z)for col in zip(*D)]==[Z]*7+[O]
    assert [sum((a*r**(j+1)/(j+1)for j,a in enumerate(col)),Z)for col in zip(*D)]==A[-1]+[Z]
    @lru_cache(None)
    def Fv(t):
        v=[O]*8
        for s in t:
            p=Fv(s)
            v=[x*dot(row,p,Z)for row,x in zip(A,v)]
        return v
    E=[];n0=0;n1=0
    for n,tset in enumerate(gather(7),1):
        for t in tset:
            if any(size(x)>5 for x in t):continue
            V=[dot(a,Fv(t),Z)for a in D]
            y=[Z]*n
            y[-1]=F(n,density(t))
            if n<=5:
                assert V==y+[Z]*(5-n);n0+=1
            else:
                H=[a-b for a,b in zip(y,V+[Z]*(n-5))]
                assert ev(H,Z,Z)==ev(H,r,Z)==0
                E.append(H+[Z]*(7-n))
                n1+=1
        if n==6:assert len(E)==20 and M(E).rank()==3
    assert n0==17 and n1==48 and M(E).rank()==5
    print('Literal forward row at',r,'with all 17 true decoder checks; actual H6 and cumulative H7 ranks 3 and 5')
    return A,D
if __name__=='__main__':forward()
