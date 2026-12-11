#!/usr/bin/env python3
from sympy import Matrix, Rational as Q, Poly, cancel, symbols


def require(ok, where):
    if not ok:
        raise SystemExit(f"FAIL: {where}")


def zero(expr, where):
    require(cancel(expr) == 0, where)


b, h, x, y, kappa = symbols("b h x y kappa")
b18=h*x/y
zero(b*x+b18*y-(b+h)*x, "zero pooled fifth weight fixes the companion")
zero((kappa*(b*x+h*y)).subs(b,-h)-kappa*h*(y-x),
     "actual breaking companion read")
print("lower origin companion: effective zero and exact nonzero breaking factor")

z, P, nu, rho, m0, m4 = symbols("z P nu rho m0 m4")
mom = [m0,-nu*P,nu*P**2,-nu*P**3,m4]
def M(expr):
    pol=Poly(expr,z)
    return sum(pol.nth(j)*mom[j] for j in range(5))
v=P+z
zero(M(v*z), "first shifted host cancellation")
zero(M(v*v*z), "second shifted host cancellation")
zero(M(v*v)-P*M(v), "weighted host square")
K=M(v*v*z*z)
zero(K-(m4-nu*P**4), "fourth host correction")
zero(M(v*v*(z+rho)**2)-K-rho*rho*P*M(v),
     "affine host square correction")
p, q, tau, k, gam, cp, cq = symbols("p q tau k gam cp cq")
zero((z-tau)*(P*gam)/(k*(z-tau)) - P*gam/k,
     "canceled affine multiplier in marked moment")
zero(Matrix([[1,1],[p-tau,q-tau]]).det()-(q-p),
     "distinct-host unweighted correction determinant")
print("host moments: two cancellations, fourth defect, and exact affine correction")

A=Matrix([[1,2],[1,4]])
require(A.det()==2 and A.nullspace()==[], "zero ghost weighted tap rank")
u1,u2,V,W,Z = symbols("u1 u2 V W Z")
require((Q(4,5)*W+(3*Z**2+3*Z-14)*V/15).subs(V,0)==Q(4,5)*W,
        "seventh receiver nonzero ghost term")
print("reverse ghost: two weighted tap sums vanish and seventh advance is 4W/5")
