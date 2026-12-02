"""Exact scope: active origin first, two distinct nonzero old profiles."""
from sympy import Rational as Q, factor, symbols
u,s,t,E=symbols('u s t E')
z=u*(3-2*s)/(2*(2*s-3*u))
k=(u/2+z)/(1-u)
assert factor(k-3*u/(2*(2*s-3*u)))==0
assert factor(z-k+2*k*s/3)==0
C=t*t*(t-s)/s**2
assert factor((z-k)*(t*t/2-s*C)-k*s*s*C+k*t**3/3)==0
def U(y,c):return y*y/2-s*c
def A(y,c,e):return (e+y**3/3-s*s*c-U(y,c))/(u*(u-1))
def B(y,c,e):return U(y,c)-u*A(y,c,e)
def G(y,c,e):return U(y,c)+u*(u*u-1)*A(y,c,e)+s**3*c-y**4/4
def H(y,c,e):return z*U(y,c)-(u**3/2+u*z)*A(y,c,e)
assert factor(G(0,0,E)-(u+1)*E)==0
assert factor(H(0,0,E)+(u*u/2+z)*E/(u-1))==0
assert factor(B(0,0,E)+E/(u-1))==0
Gs,Gt,Hs,Ht=(G(s,0,0),G(t,C,0),H(s,0,0),H(t,C,0))
p=factor(Gt*Hs-Ht*Gs)
assert factor(p-s*s*t*t*u*(s-t)**2*(2*s-3)/48)==0
print("Exact original nonhonest-old quartic cross:",p)
h=Q(3,2); kz=k.subs(s,h)
assert factor(-u/4-kz*(u/2-Q(1,3))+u/(12*(1-u)))==0
Bs,Bt=(B(s,0,0),B(t,C,0))
p=factor((Gt*Bs-Bt*Gs).subs(s,h))
assert factor(p+9*t*t*(2*t-3)**2/128)==0
print("Exact honest-boundary old indicator, original independent B,g cross:",p)
