"""Exact local dense-six head with a deliberately rough size-six primitive at x."""
from hashlib import sha256
from itertools import combinations
from functools import lru_cache
from math import prod
from pathlib import Path
from os import environ
import json,sys
import sympy as S

HERE=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",HERE.parent))
base=R/"erk12-f11-real-dense-six-three-contacts"
m=(base/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(HERE/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
import model as md

X=md.S.Symbol("X")

def read_rf(a,t):
    t=S.Rational(t)
    if a==0:return S.Integer(0)
    p=a.numer.as_expr(); q=a.denom.as_expr()
    return S.cancel(p.subs(md.T,t)/q.subs(md.T,t))

def rpq(p,t,n):
    return [read_rf(p.get((i,),md.F.zero),t)for i in range(n)]

def ev(p,x):
    return sum(u*x**i for i,u in enumerate(p))

def J(p,x):
    return sum(u*x**(i+1)/(i+1)for i,u in enumerate(p))

def poly(p):
    return sum(u*X**i for i,u in enumerate(p))

def rank(cols):
    M=[list(c)for c in cols]
    at=0
    for j in range(len(M[0])):
        h=next((i for i in range(at,len(M))if M[i][j]),None)
        if h is None:continue
        M[at],M[h]=M[h],M[at]
        pivot=M[at][j]
        for i in range(at+1,len(M)):
            if M[i][j]:
                q=M[i][j]/pivot
                M[i]=[x-q*y for x,y in zip(M[i],M[at],strict=True)]
        at+=1
        if at==len(M):break
    return at

def build(theta=S.Rational(83,40),y=S.Rational(89,100),which=1,emit=False):
    theta=S.Rational(theta); y=S.Rational(y)
    assert theta not in (0,2)
    sig=read_rf(md.sigma,theta)
    assert sig not in (0,1,y)
    hA,hB=rpq(md.HA,theta,6),rpq(md.HB,theta,6)
    n=[J(hB,y)*a-J(hA,y)*b for a,b in zip(hA,hB,strict=True)]
    d0=S.Poly(poly(n),X)
    root_poly,rem=S.div(d0,S.Poly(X*(X-1)*(X-sig),X))
    assert not rem and root_poly.degree()==2
    aa,bb,cc=root_poly.all_coeffs()
    D=bb*bb-4*aa*cc
    assert D>0
    x=(-bb+which*S.sqrt(D))/(2*aa)
    F=S.QQ.algebraic_field(S.sqrt(D))
    cv=F.from_sympy
    x,y,sig=map(cv,(x,y,sig))
    Z,O=F.zero,F.one
    old_sites=[Z,O,sig,x,y]
    assert len(set(old_sites))==5
    H=[[cv(u)for u in h]for h in (hA,hB)]
    ha,hb=H
    xa,xb,ya,yb=ev(ha,x),ev(hb,x),ev(ha,y),ev(hb,y)
    dd=xa*yb-xb*ya
    assert dd
    hx=[(a*yb-b*ya)/dd for a,b in zip(ha,hb,strict=True)]
    hy=[(xa*b-xb*a)/dd for a,b in zip(ha,hb,strict=True)]
    assert [ev(hx,x),ev(hx,y),ev(hy,x),ev(hy,y)]==[O,Z,Z,O]
    assert not J(hy,y)
    inp=md.OPENING.read_bytes()
    assert sha256(inp).hexdigest()==md.SOURCE
    old=json.loads(inp)
    def inpval(z):
        n,d=[ev([S.Rational(a)for a in p],theta)for p in z]
        return n/d
    assert all(inpval(z)for z in old["pivots"])
    row=[[cv(inpval(z)/theta)for z in p]for p in old["A"]]
    dc=[[cv(theta**j*inpval(z))for z in p]for j,p in enumerate(old["Pi"])]
    def eval_col(D,t):return [ev(c,t)for c in zip(*D,strict=True)]
    def int_col(D,t):return [J(c,t)for c in zip(*D,strict=True)]
    def corr(D,u):return [-v for v in eval_col(D,u)]+[O]
    def inject(D,h,v):
        return [[a+h[i]*b for a,b in zip(r,v,strict=True)]for i,r in enumerate(D)]
    u=[cv(z)for z in rpq(md.U,theta,5)]
    den=ev(u,sig)
    assert den
    u=[z/den for z in u]
    row.append(int_col(dc,sig))
    D9=inject([a+[Z]for a in dc],u,corr(dc,sig))+[[Z]*9]
    for i,t in ((0,Z),(7,O),(8,sig)):
        assert int_col(D9,t)==row[i]+[Z]*(9-i)
    qx=corr(D9,x);qy=corr(D9,y)
    qx11=qx+[Z];qy11=qy[:-1]+[Z,O]
    row.append(int_col(D9,x))
    row.append([u+J(hx,y)*v for u,v in zip(int_col(D9,y)+[Z],qx,strict=True)])
    D11=inject(inject([a+[Z,Z]for a in D9],hx,qx11),hy,qy11)
    for i,t in zip((0,7,8,9,10),old_sites,strict=True):
        assert eval_col(D11,t)==[cv(S.Integer(i==j))for j in range(11)]
        if i in (0,10):
            assert int_col(D11,t)==row[i]+[Z]*(11-i)
    assert [len(r)for r in row]==list(range(11))
    assert len({tuple(r+[Z]*(11-i))for i,r in enumerate(row)})==11
    ACT=[([J(hx,z),J(hy,z)],i,z)for i,z in ((7,O),(8,sig),(9,x))]
    for (a,i,z),(b,j,w) in combinations(ACT,2):
        assert a[0]*b[1]-a[1]*b[0]
    for a,i,z in ACT:
        R=[u-v for u,v in zip(int_col(D11,z),row[i]+[Z]*(11-i),strict=True)]
        assert R==[a[0]*u+a[1]*v for u,v in zip(qx11,qy11,strict=True)]
    def dot(a,b):
        return sum(u*v for u,v in zip(a,b))
    @lru_cache(None)
    def phi(t):
        p=[phi(c)for c in t]
        return [prod((dot(r,w)for w in p),start=O)for r in row]
    @lru_cache(None)
    def size(t):return 1+sum(map(size,t))
    @lru_cache(None)
    def gamma(t):return size(t)*prod(map(gamma,t))
    records=[(1,())]
    def forms(n,j=0):
        if n==0:
            yield ()
        else:
            for i in range(j,len(records)):
                k,a=records[i]
                if k>n:break
                for b in forms(n-k,i):
                    yield (a,)+b
    for n in range(2,8):
        b=list(forms(n-1))
        assert len(set(b))==len(b)
        records.extend((n,t)for t in b)
    assert len(records)==85
    for n,t in records:
        ph=phi(t)
        g=O*size(t)/gamma(t)
        if n<=6:
            assert [dot(d,ph)for d in D11]==[g if j+1==n else Z for j in range(6)]
            assert ph[9]==g*x**(n-1) and ph[10]==g*y**(n-1)
        if n==7:
            assert ph[10]==g*y**6
    assert rank([phi(t)for n,t in records if n<=5])==8
    assert rank([phi(t)for n,t in records if n<=6])==11
    assert rank([[dot(qx11,phi(t)),dot(qy11,phi(t))]for n,t in records if n==6])==2
    bad=[]
    for a,i,z in ACT:
        assert all(not (a[0]*dot(qx11,phi(t))+a[1]*dot(qy11,phi(t))) for n,t in records if n<=5)
        count=sum(bool(a[0]*dot(qx11,phi(t))+a[1]*dot(qy11,phi(t)))for n,t in records if n==6)
        assert count>0
        bad.append(count)
    safe=[]
    for n,t in records:
        if n==7 and all(size(u)<=5 for u in t):
            p=[-dot(d,phi(t))for d in D11]+[O*n/gamma(t)]
            assert all(not ev(p,u)for u in old_sites)
            safe.append(p)
    assert rank(safe)==2
    result=(F,x,y,sig,H,ACT,row,D11,qx11,qy11)
    if emit:
        print("theta/y",theta,F.to_sympy(y),"x",F.to_sympy(x).evalf(16),"sigma",F.to_sympy(sig))
        print("through-five rank 8, through-six rank 11, x/y true stage through-six; y literal and true through-seven")
        print("all three physical bad primitives lie in the original two-discrepancy span; original nonzero size-six counts",bad)
        print("safe size-seven rank two, and all three actual bad mean pairs independent")
    return result

if __name__=="__main__":
    build(emit=True)
