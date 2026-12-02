"""True first-after-origin plain fifth contacts, frozen rational low bank."""
from sympy import QQ, Poly, factor
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import os
import sys
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
base=R/'erk12-f8-separated-endpoint-quartic-old-after-three-ten'
for n,h in (('after3_low.py','fc0e3e917a7445942534b770bc160eea8c02dca250d380fc6c63413c6981690b'),
            ('after3_util.py','ad3a0319e9f01c4a99d66b83c6b500cfb5450957ded0aaefcd8ebb39f9eb3685')):
    assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from after3_low import seed,rat_solve
from after3_util import *

def pol(p):
    return Poly(sum(v*x**j for j,v in enumerate(p)),x,domain=QQ)
from sympy import symbols
x=symbols('X')
s,gg,d,*_=seed(False)
nodes=[Q(1),*s];dd=[-Q(1,2)]+[d/r for r in gg]
Y=[[y**j for y in nodes]for j in (1,2,3)]+[dd]
def coef(P):return rat_solve([list(v)for v in zip(*Y)],P)
read=coef([y*v for y,v in zip(nodes,dd)])
beta=read[-1]
assert beta
orig=[[y**4 for y in nodes],[y*y*v for y,v in zip(nodes,dd)],[Q(1),Q(0),Q(0),Q(0)]]
uc=[]
for j,P in enumerate(orig):
    W=coef(P);k=W[-1]/beta
    f=[b-k*a for a,b in zip(read,W)]
    assert f[-1]==0
    assert [sum(a*b for a,b in zip(f,v))for v in zip(*Y)]==[p-k*u*v for p,u,v in zip(P,nodes,dd)]
    uu=[Q(0),Q(0)]+[v/(k+2)for k,v in enumerate(f[:-1])]+([-Q(1,5)]if j==0 else [])
    uc.append(uu)

U=list(map(pol,uc))
J=[pol(linterp([Q(0),*s],[Q(0)]+[v*ev(uu,z,Q(0))for z,v in zip(s,gg)],Q,lambda t:None))for uu in uc]
assert all(q.eval(0)==0 for q in J)
fac=pol([Q(0)]*3+nodal(s,Q))
# Independent polynomial version of the three original local input solves.
D=linterp(nodes,dd,Q,lambda t:None)
assert D[-1]
V=[[Q(0)]*3+[Q(1)], [r-D[-1]*b for r,b in zip([Q(0)]+D,nodal(nodes,Q))][:-1],
   cards(nodes,Q,lambda t:None)[0]]
for i,a in enumerate(V):
    assert [y*ev(a,y,Q(0))for y in nodes]==orig[i]
    b=[(r-a[-1]*v/D[-1])/(j+2)for j,(r,v) in enumerate(zip(a,D))]
    assert not b.pop()
    assert pol([Q(0),Q(0)]+b+([-Q(1,5)]if i==0 else []))==U[i]

R=[]
for i,j in ((0,1),(0,2),(1,2)):
    p=U[i]*J[j]-U[j]*J[i]
    if p:
        q=p.exquo(fac).monic()
        R.append(q)
        print(i,j,factor(q.as_expr()))
assert R[0].gcd(R[1]).gcd(R[2]).is_one
print('GCD of the three original divided cross-polynomials: 1')
u=-R[-1].nth(0)
assert u==-Q(473,5198)
g=J[2].eval(u)/U[2].eval(u)
assert g==Q(12675273619,5263759215)
assert g*U[1].eval(u)==J[1].eval(u)
rr=g*U[0].eval(u)-J[0].eval(u)
assert rr==Q(242882483983139,1021139791980070380)
print('Forced candidate local clock, ratio; nonzero original first primitive residual:',u,g,rr)
