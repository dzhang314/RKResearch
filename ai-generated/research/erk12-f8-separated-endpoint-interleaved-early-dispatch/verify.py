"""Exact identities of the original interleaved earliest rows, not a formal ideal."""
from sympy import Matrix, Rational as Q, factor, symbols
u,s,t,z,Y=symbols('u s t z Y')
d=-u*u/2
M=Matrix([[u,1,s],[u*u,1,s*s],[d,z,0]])
D=u*(s-1)+2*z*(s-u)
assert factor(M.det()+s*u*D/2)==0
n=M.inv()
g=Matrix([[u**3,1,s**3]])*n
h=Matrix([[u*d,z,0]])*n
def G(y):return g[0]*y*y/2+g[1]*y**3/3-y**4/4
def H(y):return h[0]*y*y/2+h[1]*y**3/3
v=factor(G(t)*H(s)-H(t)*G(s))
assert factor(v-s**3*t*t*u*z*(s-t)**2*(u-1)/(24*D))==0
print("Original singular determinant and generic interleaved g,h cross:",v)
B0=Matrix([[0,1,0]])*n.subs(z,0)
def B(y):return B0[0]*y*y/2+B0[1]*y**3/3
v=factor((G(t)*B(s)-B(t)*G(s)).subs(z,0))
assert factor(v+s**3*t*t*(s-t)**2/(24*(s-1)))==0
print("Original independent pure-old1 cubic boundary cross:",v)
assert factor(G(Y).subs(z,0)-Y**2*(4*s*Y-6*s-3*Y**2+4*Y)/12)==0
fs=u*s*s*(2*s-3)/4
f1=-u/4
eta=-2*(3*u-2)/(3*u)
As=-2*fs/u**2
Bs=s*s/2-u*As
assert factor(u*u*As+Bs-s**3/3-eta*fs)==0
p=Matrix([[0,f1,fs]])*n.subs(z,0)
def F(y):return p[0]*y*y/2+p[1]*y**3/3
a=factor((G(Q(1))-G(s)*f1/(s*fs)).subs(z,0))
b=factor(F(1)-F(s)*f1/(s*fs))
assert factor(a+(s-1)*(4*s-5)/(12*(2*s-3)))==0
assert factor(b+u*(s-1)*(2*s-1)/(12*(2*s-3)))==0
print("Guarded real normalization and two original old1 fourth residuals:",a,b)
