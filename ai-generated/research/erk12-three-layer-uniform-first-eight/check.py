"""Exact chart-independent first-eight identities, including degree drops."""
from sympy import Poly, symbols, Rational, rem, integrate, expand, factor, resultant

X,u,v,l,k,r,z = symbols('X u v l k r z')
q = Rational
J = lambda p: integrate(p,X)


def eq(a,b):
    assert factor(a-b)==0


D = X**2+u*X+v
H = X**2+l*X+k
E = lambda f: J(v*f-f.subs(X,0)*D)


def bracket(f,g):
    a=Poly(rem(expand(f),D,X),X)
    b=Poly(rem(expand(g),D,X),X)
    return factor(a.nth(1)*b.nth(0)-b.nth(1)*a.nth(0))


M,N=bracket(E(H),H),bracket(E(H),X*H)
S=expand((M*X-N)*H)
v0=-(3+4*u)/6
Q0=6*(2*u+1)*k+(8*u+6)*l+4*u+3
res=resultant(D,H,X)
eq(E(S).subs(X,1).subs(v,v0),(4*u+3)*res.subs(v,v0)*Q0/432)
loc=lambda f:factor(f.subs(v,v0).subs(l,-q(1,2)-3*k*(2*u+1)/(4*u+3)))
eq(loc(M),-(4*u+3)*(6*k+4*u+3)**2/2592)
eq(loc(M),loc(N))
eq(loc(res),(2*u+3)*(6*k+4*u+3)**2/(72*(4*u+3)))
eq(loc(bracket(X**2*(X-1),H)),u*(6*k+4*u+3)/36)
eq(loc(bracket(X**2*(X-1),X*H)),(4*u+3)*(6*k+4*u+3)/72)
D0=X-q(2,3)
def e0(f):
    return J(-q(2,3)*f-f.subs(X,0)*D0)
h=(X-z)*H
f=(e0(H)+q(2,9)*h).subs(X,q(2,3))
g=e0(h).subs(X,1)
eq(resultant(f,g,z),(3*k+2*l+1)*(9*k+6*l+4)/243)
eq(f.subs(l,-(3*k+1)/2),-q(2,81)*(z-1))
eq(H.subs({l:-(3*k+1)/2,X:q(2,3)}),q(1,9))
print('Quadratic and linear amplitudes both place the third dirty at the first clean clock.')
D=(4-2*r)*X**2-3*X+r
H=H.subs(l,-q(1,2)-(r+1)*k/r)
H4=H*(X-1)*(X-r)
p1=D*X*(X-1);p2=k*D*(X-1)+H4
j1,j2=J(p1),J(p2);v1,v2=j1.subs(X,1),j2.subs(X,1)
fac=(r-1)*(2*k*r-4*k+r)/(60*r)
eq(v2*j1-v1*j2,fac*X**2*(X-1)**2*(X-r))
R=r**3*(6*r**2-15*r+10)
for j,b in ((j1,v1),(j2,v2)):
    eq(j.subs(X,r),R*b)
eq((H-D/(4-2*r)).subs(k,r/(4-2*r)),0)
print('The true grade-five interpolation gives J_* proportional to X^2(X-1)^2(X-r).')
print('Both original clean primitive amplitudes at r have ratio r^3(6r^2-15r+10) to their values at 1.')
