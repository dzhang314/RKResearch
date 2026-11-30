"""Exact first five reads after moving the signed repeat one position later."""
from sympy import QQ,factor
from sympy.polys.rings import ring
from math import prod
F=QQ.frac_field('r','u')
r,u=F.gens
S,Y=ring('Y',F)
def J(p):return S.from_dict({(i+1,):c/(i+1) for (i,),c in p.items()})
def a(p,i):return p.get((i,),F(0))
def ev(p,x):return p.evaluate(Y,x)
def disp(p):return factor(p.numer.as_expr())/factor(p.denom.as_expr())
def dp(a,b):return sum((u*v for u,v in zip(a,b)),F(0))
def fit(ns,vs):
    return sum((prod((Y-u for j,u in enumerate(ns) if i!=j),start=S.one)*
                (v/prod((x-u for j,u in enumerate(ns) if i!=j),start=F(1)))
                for i,(x,v) in enumerate(zip(ns,vs))),S.zero)
def cs(ns):
    return [Y*prod((Y-u for j,u in enumerate(ns) if i!=j),start=S.one)/
            (x*prod((x-u for j,u in enumerate(ns) if i!=j),start=F(1)))
            for i,x in enumerate(ns)]
g1=F(1)/6;g2=-g1;dg=g2-g1;la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1));br=[r-(6*hr+r/2-6*hr/r),6*hr,r/2-6*hr/r,F(0),F(0)]
bc=cs([F(1),r,u])
hu=g1*ev(J(bc[0]),u)/(1-g1*la*a(bc[0],3))
bu=[ev(J(c),u)+la*hu*a(c,3) for c in bc];bu=[u-sum(bu),*bu,F(0)]
Y0=[F(0),F(1),r,u,F(1)];H0=[F(0),F(0),hr,hu,F(0)]
P=fit([r,u],[(dp(b,[y**4 for y in Y0])-x**5/5)/h for x,h,b in [(r,hr,br),(u,hu,bu)]])
Q=fit([r,u],[dp(b,H0)/h for h,b in [(hr,br),(hu,bu)]])
M4=Y*(Y-1)*(Y-r)*(Y-u)
ss=lambda q:a(q,2)+3*a(q,3)/2+9*a(q,4)/5
hd=-(ev(J(M4),F(1))+g2*ss(M4))/(la*a(M4,3)+ev(P,F(1)))
bd=[ev(J(c),F(1))+g2*ss(c)+la*hd*a(c,3) for c in bc]
rd=(g2/2+hd-g1*bd[0])/dg
bd=[1-sum(bd),bd[0]-rd,*bd[1:],rd]
H0[4]=hd
gate=dp(bd,H0)-hd*ev(Q,F(1))

root0=(r+1)*u**2+r*(r-4)*u+r*r
den0=r*r*u+4*r*r+r*u*u-13*r*u+4*u*u
assert hu == -u**3*(2*r-u)/(36*(r-1)*(r-2*u))
assert hd == -(2*r-u)*(10*r*u-5*r-5*u+3)/(18*(r-1)*den0)
assert gate == (u-1)*root0**2/(6*(r-2*u)*den0**2)
assert root0.numer.as_expr().subs({"r":QQ(1,2),"u":QQ(1,6)}) == 0
print("Exact later-repeat square and rational opening r=1/2,u=1/6.")
