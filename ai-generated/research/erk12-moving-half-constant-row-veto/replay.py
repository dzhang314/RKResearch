"""The true marked third extension obstructs all constant-half meshes."""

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
Z0=prim(adj_num(U).subs(X,w),w,u,v)
Z1=prim(adj_num(X*U).subs(X,w),w,u,v)
G4=prim(S.Poly(adj_num((4*X-1)**2-(4*t-1)**2),X).nth(3),t,u,v)

Ruv=S.resultant(Z0,Z1,w)
print('degree Ruv',S.total_degree(Ruv),list((S.total_degree(p),s)for p,s in S.factor_list(Ruv)[1]),flush=True)
MV=prim(M.det(),u,v)
print('M det',MV,flush=True)
TF=S.factor_list(Ruv)[1]
Ruvfine=S.prod(p for p,s in TF if S.gcd(p,MV)==1)
tx={u:t+y,v:t*y}
G4ty=prim(G4.subs(tx),y,t)
Rty=prim(Ruvfine.subs(tx),y,t)
PR=S.Poly(S.resultant(Rty,G4ty,y),t).primitive()[1]
print('rational t resultant degree',PR.degree(),flush=True)
print('degree-96 exact resultant divided by the Gaussian quartic to power six',flush=True)

# The inverse modulo W used below is valid: y cannot be a W root.
ev0=sum(z*AA[e[0]]for e,z in S.Poly(S.expand(((X-t)*(X-y))),X).terms()).subs(X,y)
ev1=sum(z*AA[e[0]]for e,z in S.Poly(S.expand(X*((X-t)*(X-y))),X).terms()).subs(X,y)
p0,p1=S.Poly(S.expand(ev0),t),S.Poly(S.expand(ev1),t)
RR=p0.nth(0)*p1.nth(1)-p1.nth(0)*p0.nth(1)
gY=S.gcd(S.Poly(RR,y),S.Poly(W.subs(X,y),y))
print('y=W compatibility gcd',gY.as_expr(),flush=True)
assert gY.degree()==0

Pt=PR.exquo(S.Poly(W.subs(X,t)**6,t))
Pt=Pt.primitive()[1]
assert Pt.degree()==72 and S.gcd(Pt,S.Poly(W.subs(X,t),t)).degree()==0
from functools import reduce
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx
def coeffs(P,g):
    return [P.nth(i) for i in range(P.degree()+1)]
def rcoeff(q,ctx):
    n,d=q.as_numer_denom()
    return ctx(int(n))/ctx(int(d))
def form(F, vv,zz,fc):
    zs=[[v**j for j in range(S.Poly(F,*vv).degree(s)+1)]for s,v in zip(vv,zz,strict=True)]
    return sum((rcoeff(c,fc)*reduce(lambda x,y:x*y,(k[i]for k,i in zip(zs,e,strict=True)),fc.one())for e,c in S.Poly(F,*vv).terms()),fc.zero())
def basic_poly_eval(F,xx,vv,zz,fc,pc):
    pp=S.Poly(F,xx)
    return pc([form(cc,vv,zz,fc)for cc in coeffs(pp,xx)])
Ztrue0=adj_num(U)
Ztrue1=adj_num(X*U)
Zs=[Ztrue0,Ztrue1]
Z0ty=S.expand(Z0.subs(tx));Z1ty=S.expand(Z1.subs(tx))

# For the unit in suffix slot 5, the fifth receiver is a free real c4=e.
# Return the numerator of its size-eight quadratic and the last-clock gate.

def H8lead(fc,pc,t0,y0,w0):
    D=pc.gen();a,b,c=t0+y0+w0,t0*y0+t0*w0+y0*w0,t0*y0*w0
    Q=[-c,b,-a,fc.one()]
    T4=[(-D)*Q[0]]+[pc(Q[j-1])-D*Q[j]for j in range(1,4)]+[pc(1)]
    L=[[rcoeff(lam(X**j,r),fc)for j in range(7)]for r in range(3)]
    J=[[rcoeff(f(IP(K*X**j),r),fc)for j in range(5)]for r in range(3)]
    C=[[sum(T4[j]*L[r][i+j]for j in range(5))for i in range(2)]+[sum(T4[j]*J[r][j]for j in range(5))]for r in range(3)]
    return (C[0][0]*(C[1][1]*C[2][2]-C[1][2]*C[2][1])
           -C[0][1]*(C[1][0]*C[2][2]-C[1][2]*C[2][0])
           +C[0][2]*(C[1][0]*C[2][1]-C[1][1]*C[2][0]))
def tryprime(p):
    if int(Pt.LC())%p==0:return ('lead_t',p)
    pp=fmpz_mod_poly_ctx(p)
    Ft=pp([int(a)for a in coeffs(Pt,t)])
    _,facts=Ft.factor()
    N=0;profile=[]
    for ff,mult in facts:
        fc=fq_default_ctx(modulus=ff.monic(),fq_type='FQ_NMOD')
        pc=fq_default_poly_ctx(fc);t0=fc.gen()
        if ff.degree()==1:t0=fc(-int(ff[0]/ff[1]))
        G=basic_poly_eval(G4ty,y,(t,),(t0,),fc,pc)
        if G.degree()!=3:return ('lead_y',p,ff.degree())
        E=basic_poly_eval(Rty,y,(t,),(t0,),fc,pc)
        ff0=G.gcd(E)
        if ff0.degree()!=1:return ('nonlinear_y',p,ff.degree(),ff0.degree())
        y0=-ff0[0]/ff0[1]
        Y0=basic_poly_eval(Z0ty,w,(t,y),(t0,y0),fc,pc)
        Y1=basic_poly_eval(Z1ty,w,(t,y),(t0,y0),fc,pc)
        if max(Y0.degree(),Y1.degree())!=3:return ('lead_w',p,ff.degree())
        Wp=Y0.gcd(Y1)
        if Wp.degree()!=1:return ('nonlinear_w',p,ff.degree(),Wp.degree())
        w0=-Wp[0]/Wp[1];N+=ff.degree()
        zz0=basic_poly_eval(Ztrue0,X,(u,v),(t0+y0,t0*y0),fc,pc)
        zz1=basic_poly_eval(Ztrue1,X,(u,v),(t0+y0,t0*y0),fc,pc)
        qs,rem=divmod(zz1-w0*zz0,pc.gen()-w0)
        assert not rem
        if qs.degree()!=2:return ('lead_d',p,ff.degree())
        G=H8lead(fc,pc,t0,y0,w0)
        if G.gcd(qs).degree()!=0:return ('H8_lead',p,ff.degree())
        profile.append(ff.degree())
    print('actual H8 leading numerator a unit, all early fields',p,N,sorted(profile),flush=True)
    assert N==72 and sorted(profile)==[1,9,11,13,38]
    return True
assert tryprime(97) is True
