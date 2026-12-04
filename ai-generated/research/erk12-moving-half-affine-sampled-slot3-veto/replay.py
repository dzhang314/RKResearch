"""Exact sampled affine pole exclusion in suffix slot 3 of the fixed half-contact chart."""
"""Exact causal obstruction to all repeated-unit positions in the fixed half-contact polynomial state lift."""

import sympy as S
X,t,y,w,d,u,v=S.symbols('X t y w d u v')
K=X*(X-S.Rational(1,4))*(X-S.Rational(1,2))
W=66*X**4-132*X**3+84*X**2-18*X+1
sig=S.Rational(-1,9513504)
def integ(p,k=0):return sum(co/S.Rational(ex[0]+k+1)for ex,co in S.Poly(S.expand(p),X).terms())
def IP(p):return sum(co*X**(ex[0]+1)/S.Rational(ex[0]+1)for ex,co in S.Poly(S.expand(p),X).terms())
def f(p,r,k=0):return integ((1-X)*p,r)+sig*S.Poly(S.expand(p),X).nth(11-r)*k
def lam(p,r):return f(K*p,r,1)
def R(p):return S.rem(S.expand(p),W,X)

from pathlib import Path
from os import environ
from hashlib import sha256
from runpy import run_path
from math import prod

Rdir=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
src=Rdir/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(src.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
T=run_path(str(src))
ff,DD,_=T['front']()
fA=[[S.Rational(k)/2 for k in row]for row in ff]
dec=[sum(S.Rational(k)*2**j*X**j for j,k in enumerate(col))for col in zip(*DD,strict=True)]
er=lambda i:[S.Rational(i==j)for j in range(9)]
anchors=[(S.Rational(0),0),(S.Rational(1,4),8),(S.Rational(1,2),7)]
for a,i in anchors:
    assert [D.subs(X,a)for D in dec]==er(i)
    assert [IP(D).subs(X,a)for D in dec]==fA[i]+[0]*(9-i)
P=[]
for m in range(1,11):
    rv=[]
    for tau in T['levels'][m]:
        if any(T['size'](g)>5 for g in tau):continue
        # F_tau=(tau!/|tau|) Phi_tau and every forward row was scaled by 1/2.
        fv=[S.Rational(k)*S.Rational(T['fac'](tau),m*2**(m-1))for k in T['phi'](tau)]
        rv.append(S.Poly(X**(m-1)-sum(D*k for D,k in zip(dec,fv,strict=True)),X))
    if m<=5:assert all(not p for p in rv)
    else:
        P+=rv
        allowed=([K,K*(4*X-1)**2]if m==6 else [K*X**j for j in range(m-3)])
        def matrix(pp):
            return S.Matrix([[S.Poly(p,X).nth(j)for j in range(m)]for p in pp])
        assert matrix(P).rank()==len(allowed)==matrix(P+allowed).rank()
        print('original short-child cumulative span through',m,'dimension',len(allowed),flush=True)

Q0=S.Matrix([[lam(X**j,r)for j in range(4)]for r in range(4)]).inv()
AA=[sum(q*X**j for j,q in enumerate(Q0*S.Matrix([f(IP(K*X**i),r)for r in range(4)])))for i in range(5)]

assert all(lam(W*X**i,0)==0 for i in range(5))
assert [f(IP(h)*W,0)for h in (K,K*(4*X-1)**2)]==[0,0]
assert S.gcd(W,AA[0])==1
assert S.gcd(AA[0],16*AA[2]-8*AA[1]+AA[0])==1
print('Gaussian functional, nonzero quartic state, forced scalar error, and t exclusion',flush=True)



Utest=(X-t)*(X-y)
def source_poly(p):
    return sum(a*AA[j[0]]for j,a in S.Poly(S.expand(p),X).terms())
lhs=[S.Poly(S.expand(source_poly(p).subs(X,y)),t)for p in (Utest,X*Utest)]
lin_det=lhs[0].nth(0)*lhs[1].nth(1)-lhs[1].nth(0)*lhs[0].nth(1)
assert S.gcd(S.Poly(lin_det,y),S.Poly(W.subs(X,y),y)).degree()==0

rho=S.symbols('rho')
Wr=S.div(W,X-rho,X)[0]/66
Wx=S.Poly(W.subs(X,rho),rho,domain='QQ').monic()
assert Wx.is_irreducible
def remrho(p):
    return S.rem(S.expand(p),Wx.as_expr(),rho)
def rW(p):
    return remrho(S.rem(S.expand(p),Wr,X))
def rob(p,*vs):
    r=S.Poly(S.expand(p),*vs,rho).clear_denoms()[1].primitive()[1]
    return r.as_expr()
U=X**2-u*X+v
def vec(p):
    pp=S.Poly(p,X);return S.Matrix([pp.nth(i)for i in range(3)])
M=S.Matrix.hstack(*(vec(rW(U*X**i))for i in range(3)))
Madj=M.adjugate().applyfunc(remrho)
def znum(h):
    aa=sum(j*AA[e[0]]for e,j in S.Poly(S.expand(h),X).terms())
    return rW(sum(j*X**i for i,j in enumerate(Madj*vec(rW(aa)))))
Z0t=znum(U);Z1t=znum(X*U)
G4t=S.Poly(znum((4*X-1)**2-(4*t-1)**2),X).nth(2)
Z0=rob(Z0t.subs(X,w),u,v,w);Z1=rob(Z1t.subs(X,w),u,v,w)
G4=rob(G4t,t,u,v)
MV=remrho(M.det())
print('sampled z degree and det',[(S.total_degree(h),len(S.Poly(h,u,v,w,rho).terms()))for h in (Z0,Z1)],S.total_degree(MV),flush=True)
Res0=remrho(S.resultant(Z0,Z1,w))
# Divide out exactly the forced invertibility factors over the coefficient field.
DD=S.Poly(Res0,u,v,domain=S.QQ.frac_field(rho))
DV=S.Poly(MV,u,v,domain=S.QQ.frac_field(rho))
def redq(Q):
    return S.Poly(sum(remrho(k.as_expr())*u**ex[0]*v**ex[1] for ex,k in Q.terms()),u,v,domain=S.QQ.frac_field(rho))
# In fact the leading coefficient in u is independent of rho up to a unit norm.
def redalgo(a):
    n,d=S.fraction(a);return remrho(n*S.invert(d,Wx.as_expr(),rho))
mv_power=0
for j in range(3):
    qq,rr=S.div(DD,DV)
    print('division',j,'nonreduced remainder',len(rr.terms()),flush=True)
    rr=S.Poly(sum(redalgo(k)*u**ex[0]*v**ex[1]for ex,k in rr.terms()),u,v,domain=S.QQ.frac_field(rho))
    if not rr.is_zero:break
    mv_power+=1
    DD=S.Poly(sum(redalgo(k)*u**ex[0]*v**ex[1] for ex,k in qq.terms()),u,v,domain=S.QQ.frac_field(rho))
assert mv_power==2
Res=rob(DD.as_expr(),u,v)
tx={u:t+y,v:t*y}
Rty=rob(Res.subs(tx),t,y)
G4ty=rob(G4.subs(tx),t,y)
print('sampled early resultant degrees',S.Poly(Rty,t,y,rho).degree(t),S.Poly(Rty,t,y,rho).degree(y),S.Poly(G4ty,t,y,rho).degree(y),flush=True)
PR=remrho(S.resultant(Rty,G4ty,y))
print('sampled degree t resultant',S.Poly(PR,t,rho).degree(t),'terms',len(S.Poly(PR,t,rho).terms()),flush=True)

TT=S.Poly(PR,t,domain=S.QQ.frac_field(rho))
TB=S.Poly(Wr.subs(X,t),t,domain=S.QQ.frac_field(rho))
nm=0
for _ in range(12):
    qb,rb=S.div(TT,TB)
    rb=S.Poly(sum(redalgo(k)*t**ex[0]for ex,k in rb.terms()),t,domain=S.QQ.frac_field(rho))
    if not rb.is_zero:break
    nm+=1
    TT=S.Poly(sum(redalgo(k)*t**ex[0]for ex,k in qb.terms()),t,domain=S.QQ.frac_field(rho))
Pt=rob(TT.as_expr(),t)
assert nm==2 and S.Poly(Pt,t).degree()==30
print('sampled projection primitive degree',S.Poly(Pt,t).degree(),'W bars removed',nm,flush=True)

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
Z0ty=S.expand(Z0.subs(tx));Z1ty=S.expand(Z1.subs(tx))

def det3(H):
    return H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1])-H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])+H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0])
def nums3(M,v):
    return [det3([[v[r]if i==j else M[r][i]for i in range(3)]for r in range(3)])for j in range(3)]
def rest(t0,y0,w0,rh,fc,pc):
    H=pc.gen()
    QK=pc([rcoeff(S.Poly(K,X).nth(j),fc)for j in range(4)])
    U=(H-t0)*(H-y0)
    T3=U*(H-w0)
    C=QK*T3*(H-1)
    T4=T3*(H-rh)
    zv=(t0+y0,t0*y0,rh)
    z0=bpoly(Z0t,X,(u,v,rho),zv,fc,pc)
    z1=bpoly(Z1t,X,(u,v,rho),zv,fc,pc)
    det_m=form(MV,(u,v,rho),zv,fc)
    if det_m==0:return 'mod_U'
    hh=U*(z1-w0*z0)/det_m
    rr=hh(rh)
    H0=fc.zero()
    for i in range(4):
        H0+=T3[i]*form(AA[i],(X,),(rh,),fc)
    A=(1-rh)*QK(rh)
    Wr0=bpoly(Wr,X,(rho,),(rh,),fc,pc)
    Wrval=Wr0(rh)
    assert Wrval!=0
    OM=sum((Wr0[i]*rcoeff(lam(X**i,0),fc)for i in range(3)),fc.zero())/Wrval
    I=lambda h,r=0:sum((h[i]/fc(i+r+1)for i in range(h.degree()+1)),fc.zero())
    I0=lambda h:sum((h[i]*(1-rh**(i+1))/fc(i+1)for i in range(h.degree()+1)),fc.zero())
    Row=[
        [I(C*(H-rh),i)for i in range(4)],
        [I0((H-1)*H**i)for i in range(4)],
        [A*rr*I(C,i)-OM*(rr-H0)*C(rh)*rh**i for i in range(4)]
    ]
    M3=[R[:3]for R in Row];delta=det3(M3)
    if delta==0:return 'singular_scalar'
    v0=nums3(M3,[-R[3]for R in Row])
    PP=pc([z/delta for z in v0]+[fc.one()])
    N0=C*PP
    if N0(rh)==0:return 'mod_collision'
    Bsp=I(N0)*A/N0(rh)
    L=[[rcoeff(lam(X**j,r),fc)for j in range(6)]for r in range(3)]
    J=[[rcoeff(f(IP(K*X**j),r),fc)for j in range(5)]for r in range(3)]
    T=[
        [sum(T3[j]*L[r][j+i]for j in range(4))-Bsp*rh**(r+i)*T3(rh)for i in range(3)]
        for r in range(3)
    ]
    target=[sum(T4[j]*J[r][j]for j in range(5))for r in range(3)]
    R8=pc(nums3(T,target))
    gg=R8.gcd((H-1)*PP)
    if gg.degree()!=0:return ('H8_common',gg.degree())
    return True
# Finite-field controls: a bare fq_default element is never used as a Boolean.
def nz(z): return z!=0
_ZF=fq_default_ctx(113,1)
assert nz(_ZF.zero()) is False and nz(_ZF.one()) is True
print('explicit finite-field zero and nonzero controls passed',flush=True)
def tryprime(p):
    pp=fmpz_mod_poly_ctx(p)
    RW=pp([1,-18,84,-132,66])
    _,rp=RW.factor()
    if len(rp)!=4 or any(a.degree()!=1 or m!=1 for a,m in rp):return None
    pm=S.Poly(Pt,t)
    total=0;outline=[]
    for aa,_ in rp:
        r0=-int(aa.monic()[0])%p
        Ft=pp([int(pm.nth(i).subs(rho,r0))for i in range(pm.degree()+1)])
        if Ft.degree()!=pm.degree():return ('lead_t',p,r0)
        _,facts=Ft.factor(); entries=[]
        for ff,m in facts:
            fc=fq_default_ctx(modulus=ff.monic(),fq_type='FQ_NMOD')
            pc=fq_default_poly_ctx(fc);t0=fc.gen();rh=fc(r0)
            if ff.degree()==1:t0=fc(-int(ff.monic()[0]))
            if t0==rh or form(Wr.subs(X,t),(t,rho),(t0,rh),fc)==0:return ('unbalanced_t',p,r0,ff.degree())
            G=bpoly(G4ty,y,(t,rho),(t0,rh),fc,pc)
            if G.degree()!=2:return ('lead_y',p,r0,ff.degree())
            H=bpoly(Rty,y,(t,rho),(t0,rh),fc,pc)
            E=G.gcd(H)
            if E.degree()!=1:return ('nonlin_y',p,r0,E.degree())
            y0=-E[0]/E[1]
            if y0==rh or form(Wr.subs(X,t),(t,rho),(y0,rh),fc)==0:return ('unbalanced_y',p,r0,ff.degree())
            V=bpoly(Z0ty,w,(t,y,rho),(t0,y0,rh),fc,pc);U=bpoly(Z1ty,w,(t,y,rho),(t0,y0,rh),fc,pc)
            if max(V.degree(),U.degree())!=2:return ('lead_w',p,r0,ff.degree())
            P0=V.gcd(U)
            if P0.degree()!=1:return ('nonlin_w',p,r0,P0.degree())
            w0=-P0[0]/P0[1]
            if w0==rh:return ('w_equals_pole',p,r0,ff.degree())
            zz0=bpoly(Z0t,X,(u,v,rho),(t0+y0,t0*y0,rh),fc,pc)
            zz1=bpoly(Z1t,X,(u,v,rho),(t0+y0,t0*y0,rh),fc,pc)
            qs,rem=divmod(zz1-w0*zz0,pc.gen()-w0)
            assert not rem
            if qs.degree()!=1:return ('lead_d',p,r0,ff.degree())
            if fc.one() in (t0,y0,w0):return ('early_unit',p,r0,ff.degree(),t0,y0,w0)
            R=rest(t0,y0,w0,rh,fc,pc)
            if R is not True:return ('late3',p,r0,ff.degree(),R)
            entries.append(ff.degree());total+=ff.degree()
        outline.append((r0,sorted(entries)))
    assert total==120 and sorted(outline)==[(7,[1,3,8,18]),(21,[4,4,6,7,9]),(93,[1,4,25]),(107,[1,12,17])]
    print('sampled slot-3 cubic-tail and actual next-clock obstruction',p,total,sorted(outline),flush=True)
    return True
assert tryprime(113) is True
