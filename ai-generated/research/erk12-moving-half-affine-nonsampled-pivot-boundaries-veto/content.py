"""Exact unavailable-content boundary for the nonsampled affine half chart."""

import sympy as S
from fractions import Fraction
from flint import fmpz_poly, fmpq_poly, fmpz, fmpq
X,t,y,w,d,u,v=S.symbols('X t y w d u v')
K=X*(X-S.Rational(1,4))*(X-S.Rational(1,2))
W=66*X**4-132*X**3+84*X**2-18*X+1
sig=S.Rational(-1,9513504)
def integ(p,k=0):return sum(co/S.Rational(ex[0]+k+1)for ex,co in S.Poly(S.expand(p),X).terms())
def IP(p):return sum(co*X**(ex[0]+1)/S.Rational(ex[0]+1)for ex,co in S.Poly(S.expand(p),X).terms())
def f(p,r,k=0):return integ((1-X)*p,r)+sig*S.Poly(S.expand(p),X).nth(11-r)*k
def lam(p,r):return f(K*p,r,1)
def R(p):return S.rem(S.expand(p),W,X)
Q0=S.Matrix([[lam(X**j,r)for j in range(4)]for r in range(4)]).inv()
AA=[sum(q*X**j for j,q in enumerate(Q0*S.Matrix([f(IP(K*X**i),r)for r in range(4)])))for i in range(5)]
def vv(p):
    P=S.Poly(S.expand(p),X);return S.Matrix([P.nth(i) for i in range(4)])
def prim(p,*g):return S.Poly(S.expand(p),*g).clear_denoms()[1].primitive()[1].as_expr()
U=X*X-u*X+v
M=S.Matrix.hstack(*(vv(R(U*X**i))for i in range(4)))
Madj=M.adjugate()
def adj_num(h):
    p=S.Poly(S.expand(h),X)
    rhs=vv(sum(z*AA[e[0]]for e,z in p.terms()))
    return S.Poly(sum(z*X**i for i,z in enumerate(Madj*rhs)),X).as_expr()

Wm=W/66
def znum(p):
    return list(reversed(S.Poly(adj_num(p),X).all_coeffs()))
zz=[S.Poly(adj_num(p),X)for p in (U,X*U,S.Integer(1),X)]
V=[p.as_expr().subs(X,w)for p in zz]
Lc=[p.nth(3)for p in zz]
r0=prim(Lc[0]*V[1]-Lc[1]*V[0],w,u,v)
wrem=S.Poly(S.rem(Wm,U,X),X)
WA,WB=wrem.nth(0),wrem.nth(1)
Wt=Wm.subs(X,w)
MD= S.factor_list(r0)[1]
print('H7 quadratic factorization',[(S.total_degree(g),n,S.degree(g,w))for g,n in MD],flush=True)
MV=prim(M.det(),u,v)
R=prim(S.prod(g for g,n in MD if S.degree(g,w)>0),w,u,v)
L0A=Lc[0]*V[2]-V[0]*Lc[2];L0B=Lc[0]*V[3]-V[0]*Lc[3]
D=prim(((WA*(w-u)-v*WB)*V[0]-WA*Lc[0]*Wt)*L0A+((WA+w*WB)*V[0]-WB*Lc[0]*Wt)*L0B,w,u,v)
F=S.factor_list(D)[1]
print('Bv reduced numerator factorization',[(S.total_degree(g),n,S.degree(g,w))for g,n in F],flush=True)
D=prim(S.prod(g for g,n in F if S.degree(g,w)>0),w,u,v)
DR=S.prem(D,R,w)
F=S.factor_list(DR)[1]
print('Bv quotient reduced factors',[(S.total_degree(g),n,S.degree(g,w))for g,n in F],flush=True)
DR=prim(S.prod(g for g,n in F if S.degree(g,w)>0),w,u,v)
H=S.resultant(R,DR,w)
print('symmetric H7+Bv projection',S.total_degree(H),[(S.total_degree(g),n,S.degree(g,u),S.degree(g,v))for g,n in S.factor_list(H)[1]],flush=True)

LC=prim(S.Poly(R,w).LC(),u,v)

H0=next(g for g,n in S.factor_list(H)[1]if S.total_degree(g)==12)
R00=DR
L1A=Lc[1]*V[2]-V[1]*Lc[2];L1B=Lc[1]*V[3]-V[1]*Lc[3]
D1=prim(((WA*(w-u)-v*WB)*V[1]-WA*Lc[1]*Wt)*L1A+((WA+w*WB)*V[1]-WB*Lc[1]*Wt)*L1B,w,u,v)
F=S.factor_list(D1)[1]
print('alt D factors',[(S.total_degree(k),n,S.degree(k,w))for k,n in F],flush=True)
print('alt D pure MV',[(S.total_degree(k),S.total_degree(S.gcd(k,MV)))for k,n in F if S.degree(k,w)==0],flush=True)
D1=prim(S.prod(g for g,n in F if S.degree(g,w)>0),w,u,v)
DX=S.prem(D1,R,w)
G=S.factor_list(DX)[1]
print('alt DR factors',[(S.total_degree(k),n,S.degree(k,w))for k,n in G],flush=True)
Cont2=prim(S.prod(g for g,n in G if S.degree(g,w)==0),u,v)
DX=prim(S.prod(g for g,n in G if S.degree(g,w)>0),w,u,v)
Ho=S.resultant(R,DX,w)
print('alt projection factors',[(S.total_degree(k),n,S.total_degree(S.gcd(k,H0)))for k,n in S.factor_list(Ho)[1]],flush=True)
def wa(wr):
    p=S.Poly(wr,w);return p.nth(0),p.nth(1)
a,b=wa(R00);c,d=wa(DX)

C0f=S.factor_list(S.prem(D,R,w))[1]
Cont0=prim(S.prod(g for g,n in C0f if S.degree(g,w)==0),u,v)
rd0=prim(S.Poly(R00,w).nth(1),u,v)
rd1=prim(S.Poly(DX,w).nth(1),u,v)
A0=[prim(Lc[0],u,v),Cont0,rd0]
A1=[prim(Lc[1],u,v),Cont2,rd1]

from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,fmpz_poly
C=fmpq_mpoly_ctx.get(('v','u'),'lex')
def tofl(p):
    return C.from_dict({(i,j):fmpq(int(q.p),int(q.q))for (i,j),q in S.Poly(p,v,u).terms()})
def vcoef(F,pp):
    dic=F.to_dict();dv,du=F.degrees()
    return [fmpq_poly([dic.get((i,j),fmpq(0))for j in range(du+1)])%pp for i in range(dv+1)]
def cut(a):
    while a and a[-1]==0:a.pop()
    return a
class Field:
    def __init__(self,pp):
        self.pp=fmpq_poly(pp)
        self.one=fmpq_poly([1]);self.zero=fmpq_poly(0)
    def inv(self,x):
        h,a,b=x.xgcd(self.pp)
        assert h==1
        return a%self.pp
    def divrem(self,A,B):
        a=cut(A[:]);n=len(B)-1
        if len(a)<=n:return [],a
        b=self.inv(B[-1])
        q=[self.zero for _ in range(len(a)-n)]
        while len(a)>n:
            k=len(a)-n-1
            r=(a[-1]*b)%self.pp;q[k]=r
            for i,z in enumerate(B):a[k+i]=(a[k+i]-r*z)%self.pp
            cut(a)
        return cut(q),a
    def gcd(self,A,B):
        A=cut(A[:]);B=cut(B[:])
        while B:A,B=B,self.divrem(A,B)[1]
        if not A:return []
        z=self.inv(A[-1]);return [(x*z)%self.pp for x in A]

from math import isqrt
from flint import nmod_mpoly_ctx,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
def fcoeff(q,fc):
    return fc(int(q.numerator))/fc(int(q.denominator))
def pcoeff(q,fc):
    return fc(int(q.p))/fc(int(q.q))
def evu(U,uu,fc,pc):
    degv,degu=U.degrees()
    us=[uu**i for i in range(degu+1)]
    cr=[fc.zero()for _ in range(degv+1)]
    for (i,j),q in U.to_dict().items():cr[i]+=fcoeff(q,fc)*us[j]
    return pc(cr)


def fzero(P,pps):
    F=Field(P)
    G=F.gcd(vcoef(tofl(pps[0]),F.pp),vcoef(tofl(pps[1]),F.pp))
    M=vcoef(tofl(MV*LC),F.pp)
    while len(G)>1:
        Q=F.gcd(G,M)
        if len(Q)==1:break
        G,r=F.divrem(G,Q);assert not r
    return G
good=[]
for i,j in ((0,1),(1,0),(1,1)):
    a,b=A0[i],A1[j]
    Ra=S.Poly(S.resultant(a,b,v),u).primitive()[1]
    fac=Ra.factor_list()[1]
    for p,n in fac:
        P=fmpz_poly([int(p.nth(j))for j in range(p.degree()+1)])
        G=fzero(P,[a,b])
        print('content boundary exact saturated',i,j,P.degree(),n,len(G)-1,flush=True)
        if len(G)>1:good.append((i,j,P,G))
print('content boundary survivors',[(i,j,p.degree(),len(G)-1)for i,j,p,G in good],flush=True)

assert not good
