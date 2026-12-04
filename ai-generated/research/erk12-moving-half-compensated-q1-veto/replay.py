"""Exact third-receiver veto in the nonliteral first marked suffix adjoint chart."""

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

hr=S.Rational(1,2)
Z00=R((X-hr)*adj_num(U))
Z11=R((X-hr)*adj_num(X*U))
G0=R((X-hr)*adj_num((4*X-1)**2-(4*t-1)**2))
Z0=prim(Z00.subs(X,w),w,u,v)
Z1=prim(Z11.subs(X,w),w,u,v)
G4=prim(S.Poly(G0,X).nth(3),t,u,v)
Ruv=S.resultant(Z0,Z1,w)
MV=prim(M.det(),u,v)
print('compensated u,v resultant degree',S.total_degree(Ruv),[(S.total_degree(z),n)for z,n in S.factor_list(Ruv)[1]],flush=True)
RF=S.prod(p for p,n in S.factor_list(Ruv)[1]if S.gcd(p,MV)==1)
tx={u:t+y,v:t*y}
G4ty=prim(G4.subs(tx),t,y);Rty=prim(RF.subs(tx),t,y)
PR=prim(S.resultant(Rty,G4ty,y),t)
WT=W.subs(X,t)
pp0=S.Poly(PR,t);orig=pp0.degree();count=0
while pp0.rem(S.Poly(WT,t)).is_zero:
    pp0=pp0.exquo(S.Poly(WT,t));count+=1
Pt=pp0.primitive()[1]
assert orig==96 and count==6 and Pt.degree()==72
print('compensated t projection degree',orig,'quartic factors',count,'remaining',Pt.degree(),flush=True)
ev0=sum(z*AA[e[0]]for e,z in S.Poly(S.expand(((X-t)*(X-y))),X).terms()).subs(X,y)
ev1=sum(z*AA[e[0]]for e,z in S.Poly(S.expand(X*((X-t)*(X-y))),X).terms()).subs(X,y)
p0,p1=S.Poly(S.expand(ev0),t),S.Poly(S.expand(ev1),t)
RR=p0.nth(0)*p1.nth(1)-p1.nth(0)*p0.nth(1)
assert S.gcd(S.Poly(RR,y),S.Poly(W.subs(X,y),y)).degree()==0
Sv=S.expand(S.cancel(K/(X-hr))*(1-W/W.subs(X,hr)))
Av=sum(z*X**j for j,z in enumerate(Q0*S.Matrix([f(IP(Sv),r)for r in range(4)])))
print('prototype V moments adjoint',S.factor(Av),flush=True)
Z0ty=S.expand(Z0.subs(tx));Z1ty=S.expand(Z1.subs(tx))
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

def gate(t0,y0,w0,fc,pc):
    hh=rcoeff(hr,fc)
    if any(a==b for i,a in enumerate((t0,y0,w0,hh))for b in (t0,y0,w0,hh)[:i]):return 'coincide'
    WW=lambda r:form(W,(X,),(r,),fc)
    wt,wy=WW(t0),WW(y0)
    if wt==0 or wy==0:return 'mod_W'
    A0=lambda r:form(AA[0],(X,),(r,),fc)
    A1=lambda r:form(AA[1],(X,),(r,),fc)
    V=lambda r:form(Av,(X,),(r,),fc)
    pK=lambda r:(r-hh)*A0(r)-(t0-hh)*A0(t0)*WW(r)/wt
    def reconstruct(q,at_y,z):
        at_t=-(t0-hh)*q(t0)/wt
        at_y=(at_y-(y0-hh)*q(y0))/wy
        return (z-hh)*q(z)+(at_t+(at_y-at_t)*(z-t0)/(y0-t0))*WW(z)
    pkx=reconstruct(A1,t0*pK(y0),w0)
    expected=reconstruct(V,pK(y0)/(t0-hh),w0)
    actual=pK(w0)/(t0-hh)-(pkx-t0*pK(w0))/((y0-hh)*(t0-hh))
    if expected==actual:return 'gate_equal'
    return True
# Finite-field controls: a bare fq_default element is never used as a Boolean.
def nz(z): return z!=0
_ZF=fq_default_ctx(101,1)
assert nz(_ZF.zero()) is False and nz(_ZF.one()) is True
print('explicit finite-field zero and nonzero controls passed',flush=True)
def tryprime(p):
    if int(Pt.LC())%p==0:return ('lead_t',p)
    pp=fmpz_mod_poly_ctx(p)
    Ft=pp([int(Pt.nth(i))for i in range(Pt.degree()+1)])
    _,facts=Ft.factor()
    N=0;Ds=[]
    for ff,m in facts:
        fc=fq_default_ctx(modulus=ff.monic(),fq_type='FQ_NMOD');pc=fq_default_poly_ctx(fc)
        t0=fc.gen()if ff.degree()>1 else fc(-int(ff.monic()[0]))
        G=bpoly(G4ty,y,(t,),(t0,),fc,pc);R=bpoly(Rty,y,(t,),(t0,),fc,pc)
        if G.degree()!=S.Poly(G4ty,y).degree():return ('lead_y',p,ff.degree())
        Y=G.gcd(R)
        if Y.degree()!=1:return ('nonlin_y',p,ff.degree(),Y.degree())
        y0=-Y[0]/Y[1]
        G=bpoly(Z0ty,w,(t,y),(t0,y0),fc,pc);R=bpoly(Z1ty,w,(t,y),(t0,y0),fc,pc)
        if max(G.degree(),R.degree())!=3:return ('lead_w',p,ff.degree())
        U=G.gcd(R)
        if U.degree()!=1:return ('nonlin_w',p,ff.degree(),U.degree())
        w0=-U[0]/U[1]
        ans=gate(t0,y0,w0,fc,pc)
        if ans is not True:return ('failed',p,ff.degree(),ans)
        Ds.append(ff.degree());N+=ff.degree()
    assert N==72 and sorted(Ds)==[1,8,22,41]
    print('compensated first-adjoint prototype obstruction modulo',p,'distinct degree',N,sorted(Ds),flush=True)
    return True
assert tryprime(101) is True
