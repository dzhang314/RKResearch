"""Remaining sampled unit pole at the first receiver: exact small resultant."""
"""Exact causal obstruction to the fixed half-contact state lift with the early unit in slot 4."""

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
for m in range(1,10):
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

# Sampled unit pole at the first clock, t=1. Use actual H6 and H7 shifts.
def Aof(p):
    return sum(a*AA[j[0]]for j,a in S.Poly(S.expand(p),X).terms())
comp=S.Poly(Aof((4*X-1)**2-9).subs(X,y),y)
assert S.gcd(comp,S.Poly(W.subs(X,y),y)).degree()==0
Us=(X-1)*(X-y)
z0=Aof(Us);z1=Aof(X*Us)
p0=S.Poly(z0.subs(X,w),y);p1=S.Poly(z1.subs(X,w),y)
R0=p0.nth(0)*p1.nth(1)-p1.nth(0)*p0.nth(1)
assert S.gcd(S.Poly(R0,w),S.Poly(W.subs(X,w),w)).degree()==0
G=[]
for h in (Us,X*Us):
    pol=S.Poly(adj_num(h),X).nth(3).subs({u:y+w,v:y*w})
    G.append(prim(pol,y,w))
Rg=S.resultant(G[0],G[1],w)
assert S.degree(Rg,y)==24 and S.gcd(comp,S.Poly(Rg,y)).degree()==0
print('sampled unit at first: H6 cubic',S.factor(comp.as_expr()),'H7 degrees',list(map(S.total_degree,G)),'resultant degree',S.degree(Rg,y),'gcd',S.gcd(comp,S.Poly(Rg,y)).as_expr(),flush=True)
