"""Actual sextic linked source isolator and symbolic third receiver."""
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import sys
import sympy as s

here=Path(__file__).resolve().parent
R=Path(os.environ.get("RK_RESEARCH_DIR",here.parent))
P=R/"erk12-f9-three-contact-rank-one-means"
raw=(P/"MANIFEST.sha256").read_bytes()
assert sha256(raw).hexdigest()==(here/"head-manifest.sha256").read_text().strip()
for rr in raw.decode().splitlines():
    h,f=rr.split()
    assert sha256((P/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from build import A,D,T as th,old,val,sig,K,Z,O,dot,rank,pad,hor,integ,defect
from guards import interval,boxes


@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))


@lru_cache(None)
def density(t):
    return size(t)*prod(map(density,t))


def grow(t):
    yield tuple(sorted(((),)+t))
    for i,u in enumerate(t):
        for v in grow(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))


def graft(n):
    T=[(),((),)]
    for _ in range(2,n+1):
        T.append(tuple(sorted({u for t in T[-1]for u in grow(t)})))
    return T


def multiset(n):
    T=[(),((),)]
    def part(P,l,j=0):
        if not l:
            yield ()
        for i in range(j,len(P)):
            n=size(P[i])
            if n>l:
                break
            for u in part(P,l-n,i):
                yield (P[i],)+u
    for k in range(2,n+1):
        P=[u for L in T[1:]for u in L]
        T.append(tuple(sorted(tuple(sorted(u))for u in part(P,k-1))))
    return T


@lru_cache(None)
def original(t):
    v=list(map(original,t))
    return [prod((sum(x*y for x,y in zip(r,w))for w in v),start=O)for r in A]


@lru_cache(None)
def normalized(t):
    v=[(size(u),normalized(u))for u in t]
    return [prod((n*sum(x*y for x,y in zip(r,w))for n,w in v),start=O)for r in A]


def solve(M,Y):
    n=len(M[0])
    R=[list(r)+[y]for r,y in zip(M,Y,strict=True)]
    ps=[]
    for j in range(n):
        k=len(ps);i=next((i for i in range(k,len(R))if R[i][j]),None)
        if i is None:continue
        R[i],R[k]=R[k],R[i]
        a=R[k][j]
        R[k]=[v/a for v in R[k]]
        for i in range(k+1,len(R)):
            x=R[i][j]
            if x:R[i]=[v-x*w for v,w in zip(R[i],R[k],strict=True)]
        ps.append(j)
    assert all(not r[-1]for r in R[len(ps):])
    v=[Z]*n
    for r,j in reversed(list(zip(R,ps))):
        v[j]=r[-1]-dot(r[:n],v)
    assert [dot(r,v)for r in M]==list(Y)
    return v


def verify(T,ph,tag):
    assert [len(t)for t in T[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    def v(t):
        mul=K(size(t))/density(t) if ph is normalized else O
        return [x*mul for x in ph(t)]
    def h(t):
        n=size(t)
        r=pad([-dot(c,v(t))for c in D],11)
        r[n-1]+=K(n)/density(t)
        return r
    D8=[[th**j*val(x)for x in r]for j,r in enumerate(old["Pi"])]
    chi0=[-hor(list(c),sig)for c in zip(*D8,strict=True)]+[O]
    F4=[t for L in T[1:5]for t in L]
    assert all(not dot(chi0,v(t))for t in F4+list(T[5]))
    H=[]
    for n,r in ((6,2),(7,4),(8,5),(9,6),(10,7),(11,8)):
        ll=[h(t)for t in T[n]if all(size(u)<=4 for u in t)]
        assert all(not hor(f,x)for f in ll for x in (Z,sig,O))
        H.extend(ll)
        assert rank(H)==r
    safe6=[t for t in T[6]if all(size(u)<=4 for u in t)]
    hs=[h(t)for t in safe6]
    ell=solve(hs,[dot(chi0,v(t))for t in safe6])
    assert all(dot(ell,h(t))==dot(chi0,v(t))for t in safe6)
    cf=solve([v(t)for t in F4+list(T[5])],
             [Z]*len(F4)+[dot(chi0,v((u,)))-dot(ell,h((u,)))for u in T[5]])
    assert all(not dot(cf,v(t))for t in F4)
    for t in T[6]:
        q=dot(cf,v(t[0]))if len(t)==1 else Z
        assert dot(chi0,v(t))==dot(ell,h(t))+q
    assert rank([h(t)for t in T[6]])==2
    d=dot(ell,pad(defect,11))
    assert d
    lo,hi=interval(d,*boxes[1])
    assert Fraction("-0.021") < lo <= hi < Fraction("-0.020")
    V=[]; Q=[]
    for t in T[7]:
        if any(size(u)>5 for u in t):continue
        u=next((u for u in t if size(u)==5),None)
        V.append(h(t)+[dot(cf,v(u)) if u is not None else Z])
        Q.append(dot(chi0,v(t)))
    assert len(V)==28
    assert rank([r[:-1]for r in V])==3 and rank(V)==4
    E=solve(V,Q)
    assert not any(E[-1]==x for x in (Z,sig,O))
    qt=solve(list(map(list,zip(*V))),[Z]*11+[O])
    assert dot(qt,Q)==E[-1]
    print(tag+": actual size-six shifted frame, two safe directions, nonzero zero-mean lift")
    print(tag+": true size-seven pure shifted source, exact nonresonance at the old contacts")
    print(tag+": original safe cumulative ranks 2/4/5/6/7/8")

def symbolic():
    s0,t,r=s.symbols("s t r")
    k=1/(2-s0)
    rs=-1/(s0*(2-s0))
    a,b=s.symbols("a b")
    aug=s.solve([a+b-k*(t-1),-a+rs*b-(t*r+1)],[a,b])
    Fs=-k*(s0-1)-s0**3*rs/3
    F=s.Rational(1,3)+(Fs-s.Rational(1,3))*(t-1)/(s0-1)
    g1=s.cancel((-a+s0*rs*b).subs(aug)-(t*t*r+1)/2)
    g2=s.cancel((-a+s0*s0*rs*b).subs(aug)-t**3*r/3-F)
    R=s.factor(s.resultant(g1,g2,r))
    assert s.cancel(R+t*(s0-t)**2*(t-1)/(3*(s0-2)*(s0-1)))==0
    print("original two-tap third determinant = -t*(s-t)^2*(t-1)/(3*(s-2)*(s-1))")

if __name__=="__main__":
    verify(graft(11),original,"leaf graft / original")
    verify(multiset(11),normalized,"independent normalized multiset")
    symbolic()
