"""Literal F13 degree-six decoder: exact e primitive and safe seventh projection."""
from pathlib import Path
from os import environ
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from fractions import Fraction as F
from flint import arb,fmpq,ctx
import sympy as S

ctx.prec=640
here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
name="erk12-f12-six-eval-seventh-release"
p=here.parent/name
if not p.is_dir():p=R/name
m=(p/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==here.joinpath("prior.sha256").read_text().strip()
for l in m.decode().splitlines():
    h,n=l.split()
    assert sha256((p/n).read_bytes()).hexdigest()==h
sp=spec_from_file_location("prior_head",p/"head.py")
head=module_from_spec(sp);sp.loader.exec_module(head)
Z,O=arb(0),arb(1)

def rat(v):
    t=F(v)
    return fmpq(t.numerator,t.denominator)
def ar(v):return arb(rat(v))
def val(a,x):
    u=Z
    for v in reversed(a):u=u*x+v
    return u
def I(a,x=O):return sum((b*x**(j+1)/(j+1)for j,b in enumerate(a)),Z)
def row(A,x):return [val(a,x)for a in zip(*A,strict=True)]
def prim(A,x):return [I(a,x)for a in zip(*A,strict=True)]
def pad(a,n):return a+[Z]*(n-len(a))
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Z)
def zero(v):
    assert 0 in v and v.rad()<ar("1e-100"),v
def rank(A):
    a=[list(row)for row in A];i=0
    for j in range(len(a[0])):
        qs=[k for k in range(i,len(a))if 0 not in a[k][j]]
        if not qs:continue
        k=max(qs,key=lambda k:abs(float(a[k][j].mid())))
        a[k],a[i]=a[i],a[k]
        v=a[i][j]
        a[i]=[u/v for u in a[i]]
        for k in range(i+1,len(a)):
            v=a[k][j]
            a[k]=[u-v*w for u,w in zip(a[k],a[i],strict=True)]
        i+=1
        if i==len(a):break
    return i

def build(emit=False):
    A,D11,D12,old,mu,q,p= head.build()
    X=S.Symbol("X")
    K0=head.nodal(old)
    f=S.Poly(S.cancel(sum(S.Rational(v.numerator,v.denominator)*X**(i+1)/(i+1)for i,v in enumerate(K0))/X**2),X)
    C=S.Poly(90000*X**5-203000*X**4+183540*X**3-83895*X**2+19768*X-2016,X)
    assert f==C.to_field().mul_ground(S.Rational(1,630000))
    iso=f.intervals(eps=S.Rational(1,10**158))
    assert len(iso)==1
    (a,b),m=iso[0]
    assert m==1 and S.Rational("0.65277")<a<b<S.Rational("0.65278")
    assert S.gcd(C,S.Poly(sum(S.Rational(v.numerator,v.denominator)*X**i for i,v in enumerate(K0)),X))==1
    a,b=rat(a),rat(b)
    e=arb((a+b)/2,(b-a)/2)
    K=list(map(ar,K0))
    Ieh=val(K,e)
    assert 0 not in Ieh
    zero(I(K,e))
    m13=[v/Ieh for v in K]
    h=ar(old[-1])
    hin=I(m13,h)
    assert 0 not in hin
    D12=[list(map(ar,v))for v in D12]
    A=[list(map(ar,v))for v in A]
    A.append(prim(D12,e))
    q13=[-v for v in row(D12,e)]+[O]
    D13=[[u+m13[j]*v for u,v in zip(r+[Z],q13,strict=True)]
         for j,r in enumerate(D12)]
    q=[pad(list(map(ar,f)),13)for f in q]+[q13]
    cc=list(map(ar,old))+[e]
    mu=[[ar(u)for u in row0]+[I(m13,s)]for row0,s in zip(mu,cc[1:5],strict=True)]
    mu+=[[Z,Z,Z,hin]]
    for i,s in zip((0,7,8,9,10,11,12),cc,strict=True):
        zero(sum(A[i])-s)
        for j,v in enumerate(row(D13,s)):zero(v-int(i==j))
        m=mu[(7,8,9,10,11).index(i)] if i not in (0,12) else [Z]*4
        for j,(a,b) in enumerate(zip(prim(D13,s),pad(A[i],13),strict=True)):
            zero(a-b-dot(m,[p[j]for p in q]))
    assert len(D13)==7 and [len(a)for a in A]==list(range(13))
    assert all(any(0 not in v-w for v,w in zip(A[i],pad(A[j],i),strict=True))
               for i in range(13)for j in range(i))
    if emit:
        print("one genuine simple real fifth-degree primitive root e",e.str(22))
        print("13 distinct strict rows; degree-six decoder; seven literal evaluations")
        print("origin and e literal truthful primitives; former h only acquires the new onset-seven read",hin.str(13))
    return A,D12,D13,cc,mu,q,m13

if __name__=="__main__":build(True)
