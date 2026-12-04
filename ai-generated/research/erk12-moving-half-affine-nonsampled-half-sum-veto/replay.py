"""Literal q1 nonsampled affine half row with first two clocks summing to 1/2."""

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

r=S.symbols('r')
half=S.Rational(1,2)
u0=half
U0=U.subs(u,u0)
Wp=W/66
Z0=S.Poly(adj_num(U).subs(u,u0),X)
Z1=S.Poly(adj_num(X*U).subs(u,u0),X)
F0=S.Poly(Z0.nth(3),v);F1=S.Poly(Z0.nth(2),v)
VV=S.Poly(M.det().subs(u,u0),v)
gg=S.gcd(F0,F1)
print('half-sum exceptional lead gcd degree',gg.degree(),'factors',[(f.degree(),m)for f,m in gg.factor_list()[1]],flush=True)
assert all(S.gcd(f,VV).degree()>=1 for f,m in gg.factor_list()[1])
# Primitive common scale for the pole numerator and denominator.
num=F1.as_expr()+2*F0.as_expr();den=F0.as_expr()
def evar(z):
    return prim(((den*X-num)*z.as_expr()-den*z.nth(3)*Wp).subs(X,w),v,w)
E0=evar(Z0);E1=evar(Z1)
PV=S.Poly(S.resultant(E0,E1,w),v).primitive()[1]
wp0=S.Poly(S.expand(sum(S.Poly(Wp,X).nth(i)*num**i*den**(4-i)for i in range(5))),v)
print('frac pole E degrees',[(S.Poly(e,w,v).degree(w),S.Poly(e,w,v).degree(v))for e in (E0,E1)],'v degree',PV.degree(),flush=True)
print('projection factors',[(f.degree(),m,S.gcd(f,VV).degree(),S.gcd(f,wp0).degree(),S.gcd(f,F0).degree())for f,m in PV.factor_list()[1]],flush=True)
Rest=S.prod(f.as_expr()for f,m in PV.factor_list()[1]if all(S.gcd(f,q).degree()==0 for q in (VV,wp0,F0)))
assert S.degree(Rest,v)==8
print('rest degree',S.degree(Rest,v),flush=True)
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import reduce
def rcoeff(q,fc):
    n,d=q.as_numer_denom()
    return fc(int(n))/fc(int(d))
def form(F,vars,zz,fc):
    po=S.Poly(F,*vars)
    zs=[[a**j for j in range(max(0,po.degree(v))+1)]for v,a in zip(vars,zz,strict=True)]
    return sum((rcoeff(c,fc)*reduce(lambda x,y:x*y,(k[i]for k,i in zip(zs,e,strict=True)),fc.one())for e,c in po.terms()),fc.zero())
def bpoly(F,xx,vars,zz,fc,pc,cache={}):
    K=(F,xx,vars)
    C=cache.get(K)
    if C is None:
        po=S.Poly(F,xx);C=[po.nth(i)for i in range(po.degree()+1)];cache[K]=C
    return pc([form(e,vars,zz,fc)for e in C])

def rest(v0,w0,rr,fc,pc):
    H=pc.gen();U=H**2-H/2+v0
    W0=pc([rcoeff(S.Poly(Wp,X).nth(i),fc)for i in range(5)])
    detm=form(VV.as_expr(),(v,),(v0,),fc)
    assert detm!=0
    def AH(h):
        Q=pc(0)
        for i in range(h.degree()+1):
            Q+=h[i]*bpoly(AA[i],X,(v,),(v0,),fc,pc)
        return Q
    T3=U*(H-w0)
    dp,re=divmod(T3*W0(rr)-W0*T3(rr),H-rr)
    assert not re
    inv=U.inverse_mod(W0)
    Z0=((H-rr)*AH(U)*inv)%W0
    Z1=((H-rr)*AH(U*H)*inv)%W0
    Zx=((H-rr)*AH(dp)*inv)%W0
    Q0,ret=divmod(Z1-w0*Z0,H-w0)
    assert not ret
    if Q0.degree()!=2:return 'lead_d'
    Qx,ret=divmod(Zx,H-w0)
    if ret:return 'early_nonzero' # already excluded
    if Q0.gcd(Qx).degree()!=0:return 'shared_d'
    return 'next_nonzero'
# Finite-field controls: a bare fq_default element is never used as a Boolean.
def nz(z): return z!=0
_ZF=fq_default_ctx(97,1)
assert nz(_ZF.zero()) is False and nz(_ZF.one()) is True
print('explicit finite-field zero and nonzero controls passed',flush=True)
def test(p):
    pp=fmpz_mod_poly_ctx(p)
    PT=S.Poly(Rest,v)
    u0=pp([int(PT.nth(j))for j in range(9)])
    if u0.degree()!=8:return ('lead_v',p)
    count=[0,0]
    for gg,n in u0.factor()[1]:
        fc=fq_default_ctx(modulus=gg.monic(),fq_type='FQ_NMOD');pc=fq_default_poly_ctx(fc)
        v0=fc.gen()if gg.degree()>1 else fc(-int(gg.monic()[0]))
        De=form(den,(v,),(v0,),fc)
        if De==0:return ('pole_lead',p,gg.degree())
        rr=form(num,(v,),(v0,),fc)/De
        z0=bpoly(E0,w,(v,),(v0,),fc,pc);z1=bpoly(E1,w,(v,),(v0,),fc,pc)
        if z0.degree()!=2 and z1.degree()!=3:return ('lead_w',p,gg.degree())
        Q=z0.gcd(z1)
        if Q.degree()!=1:return ('nonlinear_w',p,gg.degree(),Q.degree())
        w0=-Q[0]/Q[1]
        Dm=form(VV.as_expr(),(v,),(v0,),fc)
        if Dm==0:return ('den_mod',p,gg.degree())
        if form(Wp,(X,),(rr,),fc)==0:return ('pole_W_mod',p,gg.degree())
        Q0=rest(v0,w0,rr,fc,pc)
        if Q0 not in ('early_nonzero','next_nonzero'):return ('last',p,gg.degree(),Q0)
        count[Q0=='next_nonzero']+=gg.degree()
    print('half-sum nonsampled affine veto mod',p,count,flush=True)
    assert count==[0,8]
    return True
assert test(97) is True
