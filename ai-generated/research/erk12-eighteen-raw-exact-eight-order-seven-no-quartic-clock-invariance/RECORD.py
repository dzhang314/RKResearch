#!/usr/bin/env python3
"""Full symbolic (not numerical) check of the dual and physical row arithmetic."""
import sympy as s

X,z=s.symbols("X z")
F=s.Rational
G=X**3*(X-1)**2*(X-F(4,7))
P=s.diff(G,X,2)
Q=F(5,8)*X*P+F(15,8)*s.diff(G,X)
J=lambda p:s.integrate(p,X)
ell=lambda p:s.integrate(p,(X,0,1))
def phi(p):
    p=s.Poly(s.cancel(p),X)
    return s.expand(sum(k*p.nth(i) for i,k in
                        enumerate([0,35,14,F(63,10),F(14,5),1,0])))
for w in [P,Q,X*P,X*Q]:
    assert phi(w)==0
R=s.cancel((P.subs(X,z)*Q-Q.subs(X,z)*P)/(X-z))
assert s.factor(ell(R))==9*z/98
H=s.cancel(R/ell(R))
g=[42*(7-8*z),42*(z-1)*(4*z-3),-7*(z-1)**2*(8*z-5),
   7*(z-1)*(16*z*z-5*z-5)]
T=[lambda p:p,J,lambda p:J(J(p)),lambda p:X*J(p)]
for i,(op,expected) in enumerate(zip(T,g)):
    assert s.expand(phi(op(H))-expected)==0
    for B in [P/X,Q/X]:
        cor=-126*s.cancel(B).subs(X,0) if i==0 else 0
        assert s.expand(phi(op(B))-expected.subs(z,0)*ell(B)-cor)==0
    print("symbolic dual",i,":",s.factor(expected))

# Treat w, h, k, and hB formally as independent row components.
w,h,k,hB=s.symbols("w h k hB")
Y=1-z
M0=w*Y
M1=((1-z*z)*w-h)/2
M2=w*Y-w*Y**2-h+(w*Y**3+k)/3
assert s.expand(42*(7*M0-8*M1)-g[1]*w-168*h)==0
assert s.expand(42*(7*M1-8*M2)-g[3]*w-189*h+112*k)==0
assert s.expand(42*(4*M2-7*M1+3*M0)+168*hB-g[2]*w+21*h-56*k-168*hB)==0
print("checked W dual, symbolic model for all z, two zero-fibre basis columns, three exact row expansions")
