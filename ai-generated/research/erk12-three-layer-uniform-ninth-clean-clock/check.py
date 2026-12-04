"""Exact ninth-stage projective elimination over Q."""
from sympy import symbols, Rational, integrate, expand, factor, cancel, resultant, diff, Poly, div

X,r,s,y,k = symbols('X r s y k')
half = Rational(1,2)
D = (4-2*r)*X**2-3*X+r
H2 = X**2-(half+(r+1)*k/r)*X+k
H = X*(X-1)*(X-r)
M = X**3*(6*X**2-15*X+10)
Q = 6*r**2-15*r+10
R = r**3*Q
rho = r/(2*k*r-4*k+r)
mu = -rho*k/r
lam = rho/(r-1)
def eq(v,w):
    assert factor(v-w)==0
eq(X*(X-half)-mu*D, rho*H2)
quot, rem = div(X**2*(X-1)-lam*H2*(X-r),D,X)
eq(rem,0); assert Poly(cancel(quot),X).degree()<=1
eq((X**2*(X-1)-lam*H2*(X-r)).subs(r,2), D.subs(r,2)*quot.subs(r,2))
eq(M.diff(X), 30*X**2*(X-1)**2)
P = [H*D, H*(X-half)*(X-s), -M+30*(s-r)/(r-1)*H*(X-half)]
J = [integrate(expand(f),X) for f in P]
U = [factor(f.subs(X,1)) for f in J]
V = [factor(f.subs(X,r)/R) for f in J]
eq(J[0].subs(r,half), (H**2/2).subs(r,half))
eq(U[0]*V[1]-U[1]*V[0],-(r-1)**3*(r-s)*(2*r-1)/(720*Q))
L = [factor(((r-y)*a+(y-1)*b)/(r-1)) for a,b in zip(U,V)]
J = [f.subs(X,y) for f in J]
def det(i,j):
    return (J[i]*L[j]-J[j]*L[i])/(y**2*(y-1)*(y-r))
a,b,c = [cancel(f) for f in [720*Q*det(0,1), -24*(r-1)*Q*det(0,2), -48*(r-1)*Q*det(1,2)]]
for f in (a,b,c):
    assert f.is_polynomial(r,s,y) and Poly(f,s).degree()<=1
h = (6*r**2-4*r-4)*y**2+(-18*r**3+29*r**2-14*r+5)*y+18*r**3-33*r**2+15*r
eq(b-a,-4*(y-r)*(r-1)*h)
eq(a.subs(s,y),-(y-r)*h);eq(c.subs(s,y),-(y-r)*h)
eq(resultant(diff(a,s),diff(c,s),y),-576*r*(r-1)**6*Q**3)
print('The exceptional half-scale is a square primitive; otherwise the two affine evaluations are independent.')
print('Verified the three exact ninth-row polynomials, their quadratic clock relation, and the nonzero derivative resultant.')
