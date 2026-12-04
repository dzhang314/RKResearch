"""Boundary with both linear chart leaders zero, exact guarded proof."""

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
print('lc degree',S.total_degree(LC),flush=True)
for g,n in S.factor_list(H)[1]:
    print('proj factor',S.total_degree(g),n,'gcd MV LC',S.total_degree(S.gcd(g,MV)),S.total_degree(S.gcd(g,LC)),flush=True)
for gg,n in MD:
    if S.degree(gg,w)==0: print('R discarded',S.total_degree(gg),n,S.total_degree(S.gcd(gg,MV)),flush=True)
print('DR lc degree',S.total_degree(S.Poly(DR,w).LC()),flush=True)

from flint import fmpq_mpoly_ctx, fmpq, fmpz_poly
C=fmpq_mpoly_ctx.get(('v','u'),'lex')
fv,fu=C.gens()
def tofl(p):
    return C.from_dict({(i,j):fmpq(int(q.p),int(q.q))for (i,j),q in S.Poly(p,v,u).terms()})
H0=next(g for g,n in S.factor_list(H)[1]if S.total_degree(g)==12)
Q=tofl(H0)
red=lambda p:p%Q
Wn=tofl(-S.Poly(DR,w).nth(0));Wd=tofl(S.Poly(DR,w).nth(1))
def hom(P,dim):
    p=S.Poly(P,w)
    return red(sum((red(tofl(p.nth(j))*red(Wn**j)*red(Wd**(dim-j)))for j in range(dim+1)),(fv-fv)))
A0=hom(V[0],3);Wx0=hom(Wt,4)
Rn=red(Wn*A0-tofl(Lc[0])*Wx0);Rd=red(Wd*A0)
pc=16*adj_num(X**2)-8*adj_num(X)+16*v*adj_num(S.Integer(1))
def lpoly(p):
    q=S.Poly(p,X)
    return red(Rd*(tofl(q.nth(2))+2*tofl(q.nth(3)))-Rn*tofl(q.nth(3)))
B0=lpoly(pc);B1=red((8-16*fu)*lpoly(adj_num(S.Integer(1))))
N=red(B0*B0+fu*B0*B1+fv*B1*B1)
print('using W and pole closed numerators; reduced degrees',N.degrees(),flush=True)

from math import factorial,lcm
from flint import fmpz
def integer_vcoeff(F):
    z=F.to_dict();dv,du=F.degrees()
    dd=1
    for x in z.values():dd=lcm(dd,int(x.denominator))
    pp=[fmpz_poly([int(z[(i,j)]*dd)if (i,j)in z else 0 for j in range(du+1)])for i in range(dv+1)]
    g=fmpz(0)
    for q in pp:
        for v0 in q.coeffs():g=g.gcd(v0)
    pp=[fmpz_poly([c//g for c in q.coeffs()])for q in pp]
    return pp
AA0=integer_vcoeff(Q);BB0=integer_vcoeff(N)
dQ1=max(i+j for i,Q in enumerate(AA0)for j,z in enumerate(Q.coeffs())if z)
dN1=max(i+j for i,Q in enumerate(BB0)for j,z in enumerate(Q.coeffs())if z)
assert dQ1==12 and dN1==112 and len(AA0)==13 and len(BB0)==12
sz=12*dN1

from flint import fmpq_poly
# Keep direct denominator projections small by reducing modulo H first.
Wrh=red(sum((red(tofl(S.Poly(Wm,X).nth(i))*red(Rn**i)*red(Rd**(4-i)))for i in range(5)),fv-fv))
Ur=red(Rn*Rn-fu*Rn*Rd+fv*Rd*Rd)
degs=[]
def proj(F):
    coeff=integer_vcoeff(red(F))
    n=len(coeff)-1
    md=12*max(i+j for i,Q in enumerate(coeff)for j,z in enumerate(Q.coeffs())if z)
    off=md//2
    def at(z):
        A=fmpz_poly([q(z)for q in AA0]);B=fmpz_poly([q(z)for q in coeff])
        if not B:return fmpz(0)
        return A.resultant(B)*A[12]**(n-B.degree())
    xs=[at(k-off)for k in range(md+1)]
    f=fmpz_poly([1]);q=fmpz_poly(0);s=fmpz(factorial(md))
    for j in range(md+1):
        q+=f*(s*xs[0])
        if j==md:break
        f*=fmpz_poly([off-j,1]);s//=j+1
        xs=[b-a for a,b in zip(xs,xs[1:])]
    assert q(md+1-off)==at(md+1-off)*factorial(md)
    return q.content() and fmpz_poly([z//q.content()for z in q.coeffs()])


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

assert S.total_degree(S.gcd(S.Poly(R00,w).nth(1),S.Poly(DX,w).nth(1)))==12
assert S.groebner([H0],v,u).reduce(a*d-b*c)[1]==0
assert S.gcd(H0,b)==1

Pout=proj(Wd)
pf=Pout.factor()[1]
assert sorted((P.degree(),n)for P,n in pf)==[(4,5),(10,2),(52,2)]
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

for P,n in pf:
    if P.degree()==52:continue
    F=Field(P)
    g0=F.gcd(vcoef(Q,F.pp),vcoef(Wn,F.pp))
    g0=F.gcd(g0,vcoef(Wd,F.pp))
    assert len(g0)==2
    assert F.divrem(vcoef(tofl(LC),F.pp),g0)[1]==[]
    print('both linear rep zeros: degree',P.degree(),'has actual quadratic leading zero',flush=True)
P0=next(P for P,n in pf if P.degree()==52)
prime=97
ctrl=fq_default_ctx(prime,1);assert ctrl.zero()==0 and ctrl.one()!=0
print('explicit finite-field zero and nonzero controls passed',flush=True)
PP=fmpz_mod_poly_ctx(prime)
Fc=PP([int(z)for z in P0.coeffs()])
assert Fc.degree()==52
def test(p):
    total=0;ls=[]
    for ff,m in Fc.factor()[1]:
        fc=fq_default_ctx(modulus=ff.monic(),fq_type='FQ_NMOD');pc=fq_default_poly_ctx(fc)
        u0=fc.gen()if ff.degree()>1 else fc(-int(ff.monic()[0]))
        HC=evu(Q,u0,fc,pc)
        assert HC.degree()==12
        LL=HC.gcd(evu(Wn,u0,fc,pc)).gcd(evu(Wd,u0,fc,pc))
        assert LL.degree()==1
        v0=-LL[0]/LL[1]
        e=lambda q:evu(tofl(q),u0,fc,pc)(v0)
        def wpol(h):
            pp=S.Poly(h,w)
            return pc([e(pp.nth(j))for j in range(pp.degree()+1)])
        RP=wpol(R);assert RP.degree()==2
        H=pc.gen()
        W0=pc([pcoeff(S.Poly(Wm,X).nth(j),fc)for j in range(5)])
        c0=16*adj_num(X**2)-8*adj_num(X)+16*v*adj_num(S.Integer(1))
        c1=(8-16*u)*adj_num(S.Integer(1))
        z0=[e(S.Poly(c0,X).nth(j))for j in (2,3)]
        z1=[e(S.Poly(c1,X).nth(j))for j in (2,3)]
        ZZ=[]
        for i in range(2):
            zi=wpol(V[i]);qn=H*zi-e(Lc[i])*W0
            f0=(z0[0]+2*z0[1])*zi-z0[1]*qn
            f1=(z1[0]+2*z1[1])*zi-z1[1]*qn
            ZZ.append((f0*f0+u0*f0*f1+v0*f1*f1)%RP)
        GG=RP.gcd(ZZ[0]).gcd(ZZ[1])
        if GG.degree()!=0:
            return ('H6 remainder',ff.degree(),GG.degree())
        total+=ff.degree();ls.append(ff.degree())
    print('both linear rep zeros: early companion exclusion',p,total,sorted(ls),flush=True)
    assert total==52
    return True
assert test(prime) is True
