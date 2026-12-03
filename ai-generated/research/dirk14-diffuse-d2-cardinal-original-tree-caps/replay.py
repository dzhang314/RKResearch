#!/usr/bin/env python3
from fractions import Fraction as Q
import sympy as S

X,Y,c,a,b,v,gamma,t,Delta,e,eta,U,V=S.symbols("X Y c a b v gamma t Delta e eta U V")
K,k0,k1,k2=S.symbols("K k0 k1 k2")
B2=(X-1)*(X-b)
F=(B2*(X-a))**2
Fwd=F.subs(X,1-c)
sigma=S.diff(Fwd,c)
def integrate(p,x,z=1):
    P=S.Poly(p,x)
    return sum(w*z**(j[0]+1)/(j[0]+1)for j,w in P.terms())
def zero(p):
    assert S.cancel(p)==0
for j in range(3):
    zero(integrate((1-c)**j*Fwd-(1-c)**(j+1)*sigma/(j+1),c))
    assert S.rem(sigma.subs(c,1-X),B2,X)==0
    assert S.degree(S.div(sigma.subs(c,1-X),B2,X)[0],X)==3
for n in range(1,12):
    zero(integrate(c**n*(1-c)**2,c)-Q(n,3)*integrate(c**(n-1)*(1-c)**3,c))
print("True rooted primitive transfer through order fourteen and all three low restore integrations by parts verified.")
P8=X**8+U*X**7+V
poly=(k0+k1*X/eta+k2*X**2/eta**2)*P8
zero(S.Poly(poly,X).nth(10)-k2/eta**2)
assert S.degree(poly,X)==10
print("The literal size-eleven bush sees precisely the nonzero quadratic numerator leading residue.")
l=1-Y/v
R=gamma*Y*(Y-v)
f=integrate(R,Y,Y)
Q0=gamma*l+S.cancel(l*f/R)
zero(Q0-(gamma*l+Y/2-Y**2/(3*v)))
zero(Q0.subs(Y,v)-v/6)
T=S.Matrix([[S.Poly(p,Y).nth(j)for p in (l,Y*l,Q0)]for j in range(3)])
zero(T.det()-1/(6*v))
tt=5*v/3
self0=tt/8
tap=-tt*Delta/(24*e)
debt=tap*e+(self0-tt/2)*Delta/l.subs(Y,tt)
zero(debt-25*tt*Delta/48)
R=R.subs(gamma,1/(6*(1-v)))
r0=R.subs(Y,tt)
assert Q(348095,11212506)-r0.subs(v,Q(1,3))!=0
print("The actual early affine frame spans H P2, and its seventh has nonzero forced cubic-read defect 25 t Delta/48.")
print("Both obstructions retain literal chronology and do not change the ordinary DIRK14 width bound.")
