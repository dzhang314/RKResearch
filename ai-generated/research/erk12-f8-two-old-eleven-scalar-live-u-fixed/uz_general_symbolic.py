"""Exact moving-s live-u shape, outside zero/endpoint factors."""
from sympy import QQ,factor
from sympy.polys.fields import field
from u_zero import std
from polys import ar,sum_poly
QQPU,p,u=field('p,u',QQ)
F=lambda x=0,y=1:QQPU.domain.convert(x)/QQPU.domain.convert(y)*QQPU.one
mul,lp,nd,ev,ip,J,dv=ar(F)
z,o=F(0),F(1)
s=u*(4-3*u)/(6-4*u)
B=std(p,s,u,F)
assert B['jzero']==0
E,R,iq=B['E'],B['RS'],B['jq']
cross=[lp([x*v for v in f],[y*v for v in g],-o)
       for x,f,y,g in [(E[2],R[1],E[1],R[2]),(E[0],R[2],E[2],R[0]),(E[1],R[0],E[0],R[1])]]
D=sum_poly([mul(a,b)for a,b in zip(iq,cross)],lp)
assert len(D)==8
for g in (z,z,o,s,u,u):
    assert ev(D,g)==0
    D=dv(D,g)
assert len(D)==2 and D[-1]!=0
print("s =",factor(s.as_expr()))
print("coefficient of t after all six exact factors:",factor(D[-1].as_expr()))
print("live noncollision t =",factor((-D[0]/D[1]).as_expr()))
