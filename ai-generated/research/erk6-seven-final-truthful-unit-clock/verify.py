"""Exact polynomial moment determinants and independent fixed-head rank check."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from hashlib import sha256
import os
import sympy as S
X,s,t=S.symbols('X s t')
integr=lambda p,b:S.integrate(p,(X,0,b))
f=(lambda p:integr(p,s),lambda p:S.sympify(p).subs(X,s),lambda p:integr(p,1))
g=(f[0],f[2],lambda p:integr(X*p,1))
det=lambda ps,rs:S.factor(S.Matrix([[a(p)for p in ps]for a in rs]).det())
assert S.factor(det([1,X,X**2],f)-s**2*(s-1)**2/6)==0
assert S.factor(det([(X-s)*X**j for j in range(3)],g)+s**2*(s-1)**2*(10*s*s-10*s+3)/1440)==0
assert S.factor(det([X*(X-s)*X**j for j in range(3)],g)+s**3*(s-1)**2*(5*s*s-6*s+2)/7200)==0
assert S.expand(10*(s-S.Rational(1,2))**2+S.Rational(1,2)-10*s*s+10*s-3)==0
assert S.expand(5*(s-S.Rational(3,5))**2+S.Rational(1,5)-5*s*s+6*s-2)==0
assert S.expand(integr(X**2*(X-t)**2,s)-s**3*((t-3*s/4)**2/3+s*s/80))==0
print('Exact moment determinants: three independent reads, excluded rank-three scalar cubic, excluded four-label nodal')
R=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
FWD=R/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(FWD.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
m=run_path(str(FWD))
low=[(j,t)for j in range(1,6)for t in m['levels'][j]]
T=[list(m['phi'](t))for j,t in low]
D=[[(Q(j,m['fac'](t))if i==j else 0)for i in range(1,6)]for j,t in low]
rank=m['rank']
def aug(T):
    return rank(T),rank([x+y for x,y in zip(T,D,strict=True)])
assert aug([x[:8]for x in T])==(8,9) and aug(T)==(9,9)
delr=[aug([v[:i]+v[i+1:]for v in T])for i in range(9)]
assert delr==[(8,9),(8,8)]+[(8,9)]*7
print('Exact fixed F9 nominal representability ranks: first eight (8,9); only second-column omission has retained static (8,8)')
