"""Exact rational changed F9 projection and both physical rooted censuses."""
from hashlib import sha256
from pathlib import Path
from os import environ
from fractions import Fraction as F
from functools import lru_cache
from math import prod
import sys,json
import sympy as S

d=Path(__file__).resolve().parent
n="erk12-f11-real-dense-six-three-contacts"
p=d.parent/n
if not p.exists():p=Path(environ["RK_RESEARCH_DIR"])/n
m=(p/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(d/"prior.sha256").read_text().strip()
for rec in m.decode().splitlines():
    h,name=rec.split()
    assert sha256((p/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(p))
import model as md
def poly(a,x):
    z=0
    for v in reversed(a):z=z*x+v
    return z
def I(a,x):
    return sum(v*x**(i+1)/(i+1)for i,v in enumerate(a))
def matP(D,u):
    return [poly(q,u)for q in zip(*D,strict=True)]
def matI(D,u):
    return [I(q,u)for q in zip(*D,strict=True)]
def dot(a,b):
    return sum(u*v for u,v in zip(a,b))
def rank(A):
    return S.Matrix(A).rank()
X=S.Symbol("X")

def build(theta=F(5,2),sigma=F(1,2),emit=False):
    assert theta not in (0,2) and sigma not in (0,1)
    old=md.OPENING.read_bytes()
    assert sha256(old).hexdigest()==md.SOURCE
    data=json.loads(old)
    def q(a):
        p,r=[poly(list(map(F,s)),theta)for s in a]
        assert r
        return p/r
    assert all(q(a)for a in data["pivots"])
    A=[[q(a)/theta for a in r]for r in data["A"]]
    D=[[theta**j*q(a)for a in r]for j,r in enumerate(data["Pi"])]
    assert matI(D,1)==A[7]+[0]
    a=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    v=theta*a; b=2/theta
    assert v not in (0,2)
    omega=v**3*(3*v*v-15*v+20)/16
    def Lam(g):
        return F(g.subs(X,a))-omega*F(g.subs(X,b))
    Q=X**2*(X-1)**2
    l0,l1,l2=[Lam(S.diff(Q*X**j,X))for j in range(3)]
    if theta==F(5,2):assert (l0,l1,l2)==(F(1,27),F(2,27),F(32,405))
    den=sigma*l0-l1
    if den:
        a2=(sigma*l1-l2)/den
        assert a2!=sigma
        R2=(X-sigma)*(X-a2)
    else:
        a2=None
        R2=X-sigma
    P=S.diff(Q*R2,X)
    assert Lam(P)==0
    assert P.subs(X,sigma)!=0
    y=[F(S.Poly(P,X).nth(i))for i in range(6)]
    assert I(y,1)==I(y,sigma)==0
    h=[v/poly(y,sigma)for v in y]
    row=matI(D,sigma)
    A.append(row)
    z=[-v for v in matP(D,sigma)]+[F(1)]
    D9=[[a+h[j]*b for a,b in zip(D[j]+[F(0)]if j<5 else [F(0)]*9,z,strict=True)]for j in range(6)]
    exact=[F(0),F(1),sigma]
    for i,u in zip((0,7,8),exact,strict=True):
        assert matI(D9,u)==A[i]+[F(0)]*(9-i)
        assert matP(D9,u)==[int(j==i)for j in range(9)]
    assert [len(r)for r in A]==list(range(9))
    assert len({tuple(r+[F(0)]*(9-i))for i,r in enumerate(A)})==9
    if emit:
        print("theta/sigma, second correction root",theta,sigma,a2)
        print("literal 9 strict different rows; degree-five projected decoder, primitive/evaluation at 0,1,sigma")
    return A,D9,exact

def append_leaf(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in append_leaf(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    L=[[],[()]]
    for k in range(2,n+1):
        L.append(sorted({u for v in L[-1]for u in append_leaf(v)}))
    return L
def multi(n):
    L=[[],[()]]
    db=[(1,())]
    def p(last,k):
        if k==0:
            yield ()
        else:
            for i in range(last,len(db)):
                j,t=db[i]
                if j>k:break
                for u in p(i,k-j):yield(t,)+u
    for k in range(2,n+1):
        L.append(list(p(0,k-1)))
        db.extend((k,t)for t in L[-1])
    return L

@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)

def check(A,D,cc,trees,kind):
    @lru_cache(None)
    def Phi(t):
        ch=[Phi(u)for u in t]
        return [prod(dot(r,u)for u in ch)for r in A]
    V=[];E6=[];E7=[];nr=[0,0]
    for n in range(1,8):
        for t in trees[n]:
            ph=Phi(t)
            g=F(n,density(t))
            for i,c in zip((0,7,8),cc,strict=True):
                if n<=6:assert ph[i]==g*c**(n-1)
            if n<=6:
                V.append(ph)
                nr[0]+=1
            if n<=5:
                assert [dot(r,ph)for r in D]==[g if j==n-1 else 0 for j in range(6)]
                for k,c in zip((0,7,8),cc,strict=True):
                    assert dot(A[k],ph)==g*c**n/n
                nr[1]+=1
            if n==6 or (n==7 and all(size(u)<=5 for u in t)):
                e=[-dot(r,ph)for r in D]+([g]if n==7 else [F(0)])
                if n==6:e[5]+=g
                assert all(not poly(e,c)for c in cc)
                (E6 if n==6 else E7).append(e)
    assert nr==[37,17] and len(E6)==20 and len(E7)==28
    assert rank(V[:17])==8 and rank(V)==9 and rank(E6)==2
    assert rank(E6+E7)==4
    M=[[I(p,c)for c in cc[1:]]for p in E6]
    assert rank(M)==2
    print(kind,"37 original low profiles / 17 dense-five; physical ranks 8,9; size-six source 2; safe size-six/seven joint 4; actual primitive mean rank 2")

if __name__=="__main__":
    A,D,c=build(emit=True)
    for name,fun in (("leaf-graft",graft),("multisets",multi)):
        check(A,D,c,fun(7),name)
