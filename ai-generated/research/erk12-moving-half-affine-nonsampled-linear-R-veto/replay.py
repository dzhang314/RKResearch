"""Exact linear-R boundary chart for the nonsampled affine half row."""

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

from flint import fmpq_mpoly_ctx,fmpq
C=fmpq_mpoly_ctx.get(('v','u'),'lex')
fv,fu=C.gens()
tofl=lambda p:C.from_dict({(i,j):fmpq(int(q.p),int(q.q))for (i,j),q in S.Poly(p,v,u).terms()})
QQ=tofl(LC)
red=lambda p:p%QQ
rcoef=S.Poly(R,w)
Wn=tofl(-rcoef.nth(0));Wd=tofl(rcoef.nth(1))
assert S.gcd(LC,prim(rcoef.nth(1),u,v))==1
def hom(P,dim):
    p=S.Poly(P,w)
    return red(sum((red(tofl(p.nth(j))*red(Wn**j)*red(Wd**(dim-j)))for j in range(dim+1)),fv-fv))
DD0=hom(D,S.Poly(D,w).degree());DD1=hom(D1,S.Poly(D1,w).degree())
RG=QQ.resultant(DD0,'v')
RG1=QQ.resultant(DD1,'v')
print('degenerate quadratic projections',RG.degrees(),RG1.degrees(),flush=True)
R0=RG.gcd(RG1)
print('degenerate common u degrees',R0.degrees(),[(p.degrees(),n)for p,n in R0.factor()[1]],flush=True)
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
def gategeneric(su,pr,w0,rr,fc,pc):
    H=pc.gen()
    U=H**2-su*H+pr
    WW=pc([pcoeff(S.Poly(Wm,X).nth(i),fc)for i in range(5)])
    if WW(w0)==0 or WW(rr)==0 or U(rr)==0:return 'bad_gaussian'
    if U.gcd(WW).degree()!=0:return 'bad_U'
    def ah(h):
        return sum((h[j]*pc([pcoeff(S.Poly(AA[j],X).nth(i),fc)for i in range(4)])for j in range(h.degree()+1)),pc(0))
    V=U.inverse_mod(WW)
    Z0=((H-rr)*ah(U)*V)%WW;Z1=((H-rr)*ah(U*H)*V)%WW
    if Z0(w0)!=0 or Z1(w0)!=0:return 'bad_original'
    if rr==w0:return 'bad_sampled'
    T3=U*(H-w0)
    d3,rem=divmod(T3*WW(rr)-WW*T3(rr),H-rr)
    assert not rem
    Z3=((H-rr)*ah(d3)*V)%WW
    Q3,rem=divmod(Z3,H-w0)
    if rem:return 'initial_Bv'
    Qt,rem=divmod(Z1-w0*Z0,H-w0)
    assert not rem
    if Qt.degree()!=2:return 'lead_d'
    if Q3.gcd(Qt).degree()==0:return 'next_Bv'
    return 'COMMON'

def test(prime):
    ctrl=fq_default_ctx(prime,1)
    assert ctrl.zero()==0 and ctrl.one()!=0
    print('explicit finite-field zero and nonzero controls passed',flush=True)
    PP=fmpz_mod_poly_ctx(prime)
    total=0;out={}
    for p0,n in R0.factor()[1]:
        z=p0.to_dict();du=p0.degrees()[1]
        if du==10:continue
        try:F=PP([int(z.get((0,k),fmpq(0)).numerator)*pow(int(z.get((0,k),fmpq(0)).denominator),-1,prime)%prime for k in range(du+1)])
        except ValueError:return ('bad primitive lead',prime)
        if F.degree()!=du:return ('lead_u',prime,du)
        for f,m in F.factor()[1]:
            fc=fq_default_ctx(modulus=f.monic(),fq_type='FQ_NMOD');pc=fq_default_poly_ctx(fc)
            u0=fc.gen()if f.degree()>1 else fc(-int(f.monic()[0]))
            LL=evu(QQ,u0,fc,pc)
            if LL.degree()!=QQ.degrees()[0]:return ('lead_v',prime,f.degree())
            G=LL.gcd(evu(DD0,u0,fc,pc)).gcd(evu(DD1,u0,fc,pc))
            key='none'
            if G.degree()>1:
                key='multiple'
            elif G.degree()==1:
                v0=-G[0]/G[1]
                ev=lambda p:evu(tofl(p),u0,fc,pc)(v0)
                bd=ev(rcoef.nth(1));nn=ev(-rcoef.nth(0))
                if bd==0:key='bad w'
                else:
                    w0=nn/bd
                    det=ev(MV)
                    if det==0:key='bad U'
                    else:
                        L0,L1=map(ev,Lc[:2])
                        ww=pc([pcoeff(S.Poly(Wm,X).nth(j),fc)for j in range(5)])
                        if ww(w0)==0:key='bad Ww'
                        elif L0==L1==0:key='bad piv'
                        else:
                            zx=0 if L0!=0 else 1
                            coeffs=[ev(S.Poly(zz[zx],X).nth(j))for j in range(4)]
                            z0=pc(coeffs)(w0)
                            if z0==0:key='bad pole'
                            else:
                                rho0=w0-(L0 if zx==0 else L1)*ww(w0)/z0
                                c0=16*adj_num(X**2)-8*adj_num(X)+16*v*adj_num(S.Integer(1))
                                c1=(8-16*u)*adj_num(S.Integer(1))
                                def g(p):
                                    po=S.Poly(p,X)
                                    return ev(po.nth(2))+(2-rho0)*ev(po.nth(3))
                                g0,g1=g(c0),g(c1)
                                if g0*g0+u0*g0*g1+v0*g1*g1!=0:key='comp'
                                else:key=gategeneric(u0,v0,w0,rho0,fc,pc)
            out[(du,key)]=out.get((du,key),0)+f.degree()
    assert out=={(34,'comp'):34}
    print('degree-34 part of linear R excluded by actual H6 companion',prime,sorted(out.items()),flush=True)
    return True
from flint import fmpq_poly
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

assert S.Matrix([[S.Poly(p,X).nth(j)for j in range(4)]for p in AA[:4]]).det()!=0
P10=next(p for p,n in R0.factor()[1]if p.degrees()[1]==10)
dct=P10.to_dict()
Fu=Field(fmpq_poly([dct.get((0,j),fmpq(0))for j in range(11)]))
G=Fu.gcd(Fu.gcd(vcoef(QQ,Fu.pp),vcoef(DD0,Fu.pp)),vcoef(DD1,Fu.pp))
assert len(G)==2
assert Fu.divrem(vcoef(Wd,Fu.pp),G)[1]==[]
print('degree-10 part of linear R has zero linear coefficient in its number field',flush=True)
assert test(97) is True
