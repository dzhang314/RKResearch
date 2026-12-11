#!/usr/bin/env python3
import sympy as S


def require(ok, where):
    if not ok:
        raise SystemExit("FAIL: "+where)


def zero(poly, where):
    require(S.expand(poly)==0,where)


p,r,M=S.symbols("p r M")
mom=lambda k:k*(r**(k-1)-M*p**(k-1))
ms=[mom(j+3)-(p+r)*mom(j+2)+p*r*mom(j+1) for j in [1,2,3]]
for j,m in enumerate(ms,1):
    zero(m-(r-p)*(r**(j+1)+M*p**(j+1)),"weighted moment")
zero(ms[0]*ms[2]-ms[1]**2-M*(r-p)**4*r*r*p*p,"one-atom obstruction")
print("exact echo one-atom obstruction: M (r-p)^4 r^2 p^2")

a,b,xi,R,S0=S.symbols("a b xi R S0")
u1,u2=S0*(b-xi),-R*(a-xi)
zero(R*(a-xi)*u1+S0*(b-xi)*u2,"input raw kernel")
zero(R*a*u1+S0*b*u2-xi*(R*u1+S0*u2),"fixed raw eigenvalue")
zero(R*u1+S0*u2-R*S0*(b-a),"nonzero raw quotient")
print("exact two-raw quotient clock eigenvalue xi")

z,V,W=S.symbols("z V W")
rhs1=(-14*V+12*W)/15
rhs2=2*z*V
zero((rhs1-rhs2).subs(W,(15*z+7)*V/6),"origin raw primitive calibration")
print("exact exceptional raw-zero primitive normalization")
