"""Original half-front spans and the zeroth-moment obstruction at a repeated nonunit terminal."""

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
for m in range(1,12):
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

assert S.gcd(AA[0],16*AA[2]-8*AA[1]+AA[0])==1
print('H11 span and coprime consequences for a faster half contact',flush=True)

h0=K;h1=K*(4*X-1)**2
a0=AA[0];a1=16*AA[2]-8*AA[1]+AA[0]
E0,E1=integ(IP(h0)-K*a0),integ(IP(h1)-K*a1)
assert E0==S.Rational(1,294) and E1==S.Rational(1,882)
g=S.factor(a1*E0-a0*E1)
assert S.expand(g-X*(2*X-1)*(4*X-1)/882)==0
print('exact repeated-terminal zeroth residuals and first-clock cubic',E0,E1,g,flush=True)

front_profiles=[T['phi'](tau)for lev in T['levels'][1:6]for tau in lev]
assert T['rank'](front_profiles)==9
print('exact front graph rank through size five',T['rank'](front_profiles),flush=True)
