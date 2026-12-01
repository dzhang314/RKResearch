"""Exact bivariate entrance resultant and fixed-fibre nonidentity for the movable horizon."""
import runpy
import sys
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from flint import fmpz_mpoly_ctx
import sympy as S
from fractions import Fraction

l,r,t,Y=S.symbols("l r t Y")
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+5*x/33-Q(1,132)
G4=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
D=S.cancel((G4(l)*G(r)-G4(r)*G(l))/(r-l))
Num=D*(Y-l)*G(Y)+G(r)*(G(l)*G4(Y)-G4(l)*G(Y))
m0=S.cancel(Num.subs(Y,t)/((t-l)*(t-r)))
Sv=lambda x:x*x*(x-r)**2
Is=lambda x:x**5/5-r*x**4/2+r*r*x**3/3
f0=S.cancel((G(l)*(Is(t)-Sv(t)*(t-l))-G(t)*Is(l))/(t-l))
ctx=fmpz_mpoly_ctx.get(("t","l","r"))
def prim(f):return S.Poly(f,t,l,r,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()
def ff(fr):return ctx.from_dict({k:int(v)for k,v in S.Poly(fr,t,l,r,domain=S.ZZ).terms()})
def rr(f):return sum(int(k)*l**i*r**j for (a,i,j),k in f.to_dict().items())
M,F=prim(m0),prim(f0)
m,f=ff(M),ff(F)
assert m.degrees()==(4,4,4) and f.degrees()==(4,5,2)
from flint import fmpz_poly,fq_default_ctx,fq_default_poly_ctx,nmod_poly,fmpz_mod_poly_ctx
from itertools import permutations
from math import lcm,prod
def base(K,l,r):
 P=fq_default_poly_ctx(K);X=P.gen();e=K(1)
 G=X**5-e*5/2*X**4+e*25/11*X**3-e*10/11*X**2+e*5/33*X-e/132
 H=X**4-2*X**3+e*4/3*X**2-e/3*X+e/42
 if r==l or r==1 or l==1 or any(x.is_zero() or G(x).is_zero()for x in (r,l)):return "old clock",
 d=H(l)*G(r)-H(r)*G(l)
 if d.is_zero():return "d",
 ep=(r-l)*G(l)*G(r)/d
 h=l+(r-l)*G(r)*H(l)/d
 N=(X-h)*G+ep*H
 if N(0).is_zero() or N(1).is_zero() or N.gcd(N.derivative()).degree():return "mesh",
 M,rr=divmod(N,(X-l)*(X-r))
 assert rr.is_zero() and M.degree()==4
 return P,X,G,N,M

Sr=Y*Y*(Y-r)**2
T1=(Sr*(Y-l)).diff(Y)
A=S.expand(Sr.subs(Y,l)*T1.subs(Y,t)-T1.subs(Y,l)*Sr.subs(Y,t))
assert S.cancel(A-2*Sr.subs(Y,l)*(t-l)*t*(t-r)*(2*t-r))==0
U,V=[ff(prim(q.subs(t,r/2)))for q in (m0,f0)]
assert U.degrees()==(0,4,8) and V.degrees()==(0,5,6)
K0=U.resultant(V,'r')
cd=K0.to_dict(); assert all(i==k==0 for i,j,k in cd)
ss=fmpz_poly([cd.get((0,j,0),0)for j in range(K0.degrees()[1]+1)])
c,fs=ss.factor()
assert ss==c*prod(f**m for f,m in fs) and sorted((f.degree(),m)for f,m in fs)==[(1,4),(4,4),(44,1)]
J=next(f for f,m in fs if f.degree()==44)
G0=S.Poly(G(l),l,domain=S.QQ).clear_denoms()[1].primitive()[1]
G0=fmpz_poly([int(v)for v in reversed(G0.all_coeffs())])
assert ss.degree()==64 and all((G0%f).is_zero()for f,m in fs if f!=J)
assert J.content()==1
def red(F,l,p):
    f=[0]*(F.degrees()[2]+1)
    for (a,i,j),v in F.to_dict().items():
       assert a==0; f[j]=(f[j]+int(v%p)*pow(l,i,p))%p
    return nmod_poly(f,p)
def geom(F,l,r):
    v=base(F,F(l),r)
    assert not isinstance(v[0],str)
    P,X,G,N,M=v; t=r/2
    assert not t.is_zero() and t!=1 and t!=r and t!=F(l)
    Q,rem=divmod(M,X-t)
    assert rem.is_zero() and Q.degree()==3
    def Ig(f):return P([F(0)]+[a/(i+1)for i,a in enumerate(f.coeffs())])
    IS=Ig(X*X*(X-r)**2)
    return P,X,G,N,Q,t,Ig,IS

def masks(F,ls,r):
    P,X,G,N,M,t,Ig,IS=geom(F,ls,r);l=F(ls)
    roots=[x for x,m in M.roots()]
    assert len(roots)==3 and all(not G(x).is_zero()for x in (l,r,t,*roots))
    ys=[l,r,t,*roots]
    NC=X*(X-1)*N
    e,z=F(1),F(0)
    def wt(y):
        v,u=divmod(NC,X-y);assert u.is_zero() and not v(y).is_zero()
        return Ig(v)(e)/v(y)
    ws=[wt(y)for y in ys]
    u1=sum((a*(1-x)*G(1-x)for a,x in zip(ws,ys)),z)
    A=u1*IS(l);B=ws[1]*(G(r)*IS(l)-G(l)*IS(r));g=G(1)
    De=g*A-B*(1-r)*G(r)
    assert not A.is_zero() and not B.is_zero() and not De.is_zero()
    xx=[1-y for y in roots]+[1-r]
    census=[]; counts=[0]*4
    for perm in permutations(range(4)):
        counts[perm.index(3)]+=1
        _,iq,ip,is_=perm
        q,p,s=(xx[i]for i in (iq,ip,is_))
        h=X*(X-1)*(X-p)*(X-s)
        vp,vq,vs=p*G(p),q*G(q),s*G(s)
        def rows(v):
            I=Ig(v)
            if is_==3:return (De*I(p)-vp*(A*I(1)+B*I(s)),vp*I(q)-vq*I(p))
            def row(x,w,j):
                f=vs*I(x)-w*I(s)
                if j==3:f=B*f+A*(vs*I(1)-g*I(s))
                return f
            return row(p,vp,ip),row(q,vq,iq)
        a,b=rows(h);c,d=rows(X*h)
        if (a*d-b*c).is_zero():census.append(perm)
    assert counts==[6]*4
    return census


possible=(1<<44)-2
for pp in (13,17,23,37,47):
    assert bool(S.isprime(pp))
    rp=nmod_poly([int(v%pp)for v in J.coeffs()],pp)
    assert rp.degree()==44
    c,ff=rp.factor()
    assert rp==c*prod((a**m for a,m in ff),start=nmod_poly([1],pp))
    ds=1
    for a,m in ff:
        for _ in range(m):ds |= ds << a.degree()
    possible &= ds
assert possible==0

p0,l0,r0=29,27,22
a=nmod_poly([int(v%p0)for v in J.coeffs()],p0)
assert a.degree()==44 and a(l0)==0 and a.derivative()(l0)!=0
u,v=red(U,l0,p0),red(V,l0,p0)
assert u.degree()==8 or v.degree()==6
assert u.gcd(v)==nmod_poly([-r0,1],p0)
K=fq_default_ctx(p0,degree=1)
P,X,G,N,M,t,Ig,IS=geom(K,l0,K(r0))
assert t==11
assert [int(v)for v in N.coeffs()]==[8,18,2,8,6,6,1]
assert sorted((v.degree(),m)for v,m in M.factor()[1])==[(1,1),(2,1)]
K=fq_default_ctx(p0,degree=2)
assert masks(K,l0,K(r0))==[]
print("actual evaluation determinant: only the original t=r/2 branch")
print("exact projection degree 64: one live irreducible label degree 44")
print("simple place (29,l=27,r=22,t=11), splitting degree 2, three nonzero paired guards")
print("PASS: true first-two rank drop; 24 original late tests, six at each actual r placement")
