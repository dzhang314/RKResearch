"""Independently pin exact primitives and the real fixed-fibre first-two failure."""
from fractions import Fraction as Q
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import sys
import sympy as S
p=Path(__file__).resolve().parents[1]/'erk12-f8-r5-ten-scalar-eleven'
sys.path.insert(0,str(p))
import proof11 as V
from front import V as FT,profile
A,D,R=profile(None)
for t in FT.levels[5]:
    if not all(FT.size(u)<=4 for u in t):continue
    h=R(t);F=FT.prim(h)[:8];HF=[Q(0)]+F[:7]
    for t1,g in [((t,),F),((t,()),HF)]:
        a=[c-d for c,d in zip(R(t1),g,strict=True)]
        assert all(not FT.at(a,x)for x in [Q(0),Q(1,2),Q(1)])
        assert not any(a[FT.size(t1):])
Y,p,s,m=S.symbols('Y p s m',nonzero=True)
r=2*m/3
B=Y*(Y-m)*(Y-r);F=Y*(Y-m)*(Y-m/2)
IQ=Y**2*(Y-p)*(Y-m)**2/5;q=S.diff(IQ,Y)
I=lambda f,x:S.integrate(f,(Y,0,x))
D1=Y*(Y-m)/(r*(r-m))
assert S.expand(I(B,p)-p*p*(12*m*m-20*m*p+9*p*p)/36)==0
assert S.expand(I(F,p)-p*p*(p-m)**2/4)==0
M=S.factor(I(D1,m)/I(B,m))
assert M==27/m**3 and S.factor(D1-M*B+M*F)==0
assert S.factor(q.subs(Y,p)-p*p*(p-m)**2/5)==0
assert S.expand(IQ.subs(Y,p))==0 and S.expand(IQ.subs(Y,m))==0
d=lambda f: S.cancel(f.subs(Y,p)*IQ.subs(Y,s)/q.subs(Y,p)-I(f,s))
E=(p-m)*I(B,p)*d(F)-(s-m)*I(F,p)*d(B)
u,v=S.symbols('u v')
H=-36*u+24*v+79*u*u-23*u*v-24*v*v-45*u**3-44*u*u*v+60*u*v*v+45*u**3*v-36*u*u*v*v
assert S.factor(E+p*s**2*(s-m)*(p-s)*m**4*H.subs({u:p/m,v:s/m})/144)==0
assert S.factor(B.subs(Y,p)*F.subs(Y,s)-B.subs(Y,s)*F.subs(Y,p)-
                p*(p-m)*s*(s-m)*(r-m/2)*(p-s))==0
_,a=V.check(verbose=False)
vals=a[0];up,sv=vals[0]/V.m,vals[1]/V.m
f=H.subs({u:0,v:0});N=V.Z
for (i,j),c in S.Poly(H,u,v).terms():N+=V.rat(str(c))*up**i*sv**j
assert V.rat('-.8431e1')<N<V.rat('-.84309e1')
print('11 true original grade-six forward pairs; forced kernel, exact chronological polynomial; root gate',N.str(14))
