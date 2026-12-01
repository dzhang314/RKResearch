"""Actual nine-row source, both true father words and resonance arithmetic."""
from pathlib import Path
from runpy import run_path
from hashlib import sha256
import os
import sympy as s
from fractions import Fraction as F
root=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
source=root/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(source.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
mod=run_path(str(source))
X,d=s.symbols('X d')
W=X*(1-X)
G=(X-s.Rational(1,2))*(66*X**4-132*X**3+84*X**2-18*X+1)/66
assert s.gcd(G,G.subs(X,X/2),X)==1
assert all(s.integrate(G*W*X**j,(X,0,1))==0 for j in range(5))
mod['verify']()
I,subst,rho,levels,A,D,rank=[mod[x]for x in ('I','subst','rho','levels','A','D','rank')]
Z=F(0)
P=(F(0),F(1,2),F(1))
for j,x in [(0,F(0)),(7,F(1)),(8,F(1,2))]:
    assert [subst(I(row),x)for row in zip(*D)]==A[j]+[Z]*(9-len(A[j]))
diff=lambda a,b:[a-b for a,b in zip(a,b,strict=True)]
cut=lambda a,b:diff(a[:8],b[:8])
n=0
for t in levels[6]:
    f=rho(t)
    f1=rho((t,))
    f2=rho(((t,),))
    g=rho(((),t))
    assert all(subst(c,x)==0 for x in P
        for c in [cut(f1,I(f)),cut(f2,I(f1)),cut(g,[Z]+I(f))])
    n+=1
assert n==20
k=X*(X-d)*(2*X-d)
h=[k,k*(2*X-d)**2]
IP=[s.integrate(g,X) for g in h]
assert all(s.factor(g.subs(X,d)-g.subs(X,0))==0 for g in IP)
assert all(s.rem(s.expand(g-g.subs(X,0)),X**2*(X-d)**2,X)==0 for g in IP)
line=s.expand(IP[1]-IP[1].subs(X,0)-(IP[1].subs(X,d/2)-IP[1].subs(X,0))*
             (IP[0]-IP[0].subs(X,0))/(IP[0].subs(X,d/2)-IP[0].subs(X,0)))
assert s.factor(line-X**2*(X-d)**2*(2*X-d)**2/3)==0
print('all 20 actual unary/twice-unary/leaf-parent triples preserve the literal three forward contacts')
print('true scaled midpoint-zero primitive = X^2(X-d)^2(2X-d)^2/3; gcd(G5(X),G5(X/2))=1')
