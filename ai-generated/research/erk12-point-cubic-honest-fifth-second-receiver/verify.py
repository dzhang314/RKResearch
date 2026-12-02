"""Exact primitive alias and first/second forced clock, before any weight solve."""
from sympy import QQ, Poly, factor
from sympy.polys.fields import field
K,s,t,z=field('s t z',QQ)
o=K(1)
den=(s-2*t)*(2*s-t)
D=s*s-4*s*t+t*t
N=lambda y:s*t*(s+t)+D*y
U=lambda y:-s*t*y*y/2+(s+t)*y**3/3-y**4/4
V=lambda y:-s*t*(s+t)*y*y/2+(s*s+s*t+t*t)*y**3/3-y**5/5
P=lambda y:-s*t*(s+t)*y*y/24+(s*s-s*t+t*t)*y**3/36
assert U(s)==s**3*(s-2*t)/12 and U(t)==t**3*(t-2*s)/12
line=lambda f:f(s)/U(s)+(f(t)/U(t)-f(s)/U(s))*(z-s)/(t-s)
fac=z*z*(z-s)*(z-t)
assert (V(z)-U(z)*line(V))==-fac*N(z)/(10*den)
assert (P(z)-U(z)*line(P))==fac*N(z)/(8*den)
print('Two independent original first fifth inputs give opposite multiples of N(x)')
x=-s*t*(s+t)/D
assert N(x)==0
S=s+t+x;B=s*t+(s+t)*x;C=s*t*x
nod=(z-s)*(z-t)*(z-x)
q=[C,-B,S]
assert z**3-sum(v*z**i for i,v in enumerate(q))==nod
p=[-C/4,B/4-s*t/2,(s+t)/3-S/4]
assert U(z)/z-sum(v*z**i for i,v in enumerate(p))==-nod/4
A=lambda y:C*y*y/2-B*y**3/3+S*y**4/4-y**5/5
B0=lambda y:-C*y*y/8+(B/4-s*t/2)*y**3/3+((s+t)/3-S/4)*y**4/4
orig=A(z)*line(B0)-B0(z)*line(A)
assert orig==-fac*(z-x)*N(z)/(10*den)
print('Second receiver: exact undivided original cross equals -z²(z-s)(z-t)(z-x)N(z)/(10(s-2t)(2s-t))')
