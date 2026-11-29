"""Recompute the cubic/Q contact and its exact root count without numeric fitting."""
import json
from fractions import Fraction as F
from pathlib import Path
from math import prod
import sympy as S
H=Path(__file__).resolve().parent;data=json.loads((H/'geometry.json').read_text());a,L=map(F,(data['a'],data['L']));y=list(map(F,data['early_y']));g=list(map(F,data['early_g']));T=list(map(F,data['T']));Q=list(map(F,data['Q']));x=S.symbols('x');old=[0,a,-5*a/3,-a];v=[z/L for z in y]+[1-p for p in old];assert len(set(v))==10
for i in range(1,6):
 p=S.Poly(prod((x-S.Rational(z)) for j,z in enumerate(v)if j!=i)*sum(S.Rational(t)*x**k for k,t in enumerate(T)),x);I=sum(c/(k[0]+1)for k,c in p.terms());assert g[i]*I==v[i]*sum(b*v[i]**k for k,b in enumerate(Q))
pol=S.Poly(sum(q*x**n for n,q in enumerate(T)),x);assert S.gcd(pol,pol.diff()).degree()==0
for lo,hi in [(F(159,1000),F(160,1000)),(F(856,1000),F(857,1000)),(F(1098,1000),F(1099,1000))]:assert pol.count_roots(S.Rational(lo),S.Rational(hi))==1
assert all(pol.eval(S.Rational(z))!=0 for z in v);print('Cubic contact at all five rational early sites exactly; three distinct real roots in (0.159,0.160), (0.856,0.857), (1.098,1.099), disjoint from every other label.')
# All-eight-input endpoint identities, not just scalar tests.
raw=json.loads((H.parent/'dirk13-two-free-copy-eight-bank/generic-eight.json').read_text());r=F(-5,3)
def read(a):
 p,q=a;return sum(F(v)*r**i for i,v in enumerate(p))/sum(F(v)*r**i for i,v in enumerate(q))
A=[[read(q) for q in row]for row in raw['A']];D=[[read(q)for q in row]for row in raw['D']];assert [sum((-1)**k*D[k][i]for k in range(6))for i in range(8)]==[F(i==6)for i in range(8)];assert all(A[6][i]==sum(F((-1)**(k+1),k+1)*D[k][i]for k in range(6))+F(71,264)*D[5][i]for i in range(8));print('At r=−5/3 old −1 is an exact point copy, with literal full physical row J_-D+(71/264)[X^5]D.')
import sys
sys.path.insert(0,str(H.parent/'dirk13-twelve-live-label-real12'))
from symbolic import causal
res=causal(list(map(S.Rational,y)),list(map(S.Rational,g)),5,mon=True)
assert not any(res[:5]) and res[5]!=0
print('The rational early reverse rows satisfy all seven paid adjoint reads; the extra sixth surplus was not assumed zero.')
