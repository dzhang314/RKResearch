#!/usr/bin/env python3
from itertools import combinations
from math import factorial
from sympy import Matrix, Rational as Q, diag, expand, symbols


def require(ok, where):
    if not ok:
        raise SystemExit(f"FAIL: {where}")


def zero(expr, where):
    require(expand(expr) == 0, where)


x, z, s, V, W = symbols("x z s V W")
f = x**2 * (2 - x)
k = x**2 * (x - 1) * (3*x - 7) / 3
r1 = (x*x - V)/2
r2 = (x**3 - V)/3
r3 = (x**4 + (x - 2)*V)/4
u1, u2 = 2*r1-r2, (r2-r1)/2
zero(u1 + 2*u2 - r1, "first primitive")
zero(u1 + 4*u2 - r2, "second primitive")
zero(4*(r3-u1-8*u2) - (x-2)*(x*x*(x-2)+V),
     "sixth harmonic compatibility")
zero(((1-x)*V-u1).subs(V, f) - k, "sixth fifth-head read")

PolyV = (x*x+x-3)/5
r4 = x**5/5 + PolyV*V - W/5
for at, vv, ww, target in [
    (1, 1, 0, 0),
    (2, -4, 0, 4),
    (2, s, -(s+4)/3, (20+2*s)/3),
]:
    zero(r4.subs({x:at, V:vv, W:ww}) - target,
         "fourth primitive first-five calibration")
zero(r4.subs({V:f, W:k}) - (u1+16*u2).subs(V, f),
     "fourth primitive at the sixth receiver")
advance_v = (1-x)*V
advance_xv = W + advance_v
advance_k1 = r4-4*r3+4*r2+advance_xv-2*advance_v
advance_k2 = r4-(z+3)*r3+(3*z+2)*r2-2*z*r1
zero(15*advance_k1-((3*x*x+3*x-14)*V+12*W+
                   3*x**5-15*x**4+20*x**3), "seventh first advance")
zero(advance_k1+4*advance_k2-(x-z)*(x-2)*(V-f),
     "seventh independent advance")
print("exact inlet: three primitive equations, sixth profiles, fourth calibration, two seventh identities")

ijs = range(1,6)
Bj = Matrix(5,5,lambda i,j: Q(factorial(i+1)*factorial(j+1),factorial(i+j+4)))
B0 = Matrix(5,5,lambda i,j: Q(factorial(i+1)*factorial(j+1),factorial(i+j+3)))
Bc = Matrix(5,5,lambda i,j: Q(factorial(i+1)*factorial(j+2),factorial(i+j+4)))
Ds = diag(2,3,4,5,6)
require(Bj.det() != 0, "anchored once-advance invertibility")
require(Bc == Bj*Ds and B0 == Ds*Bj+Bj*Ds, "anchored identities")
require(Bj.inv()*Ds*Bj == Matrix([
    [38,2,0,0,0],[-360,-3,3,0,0],[1200,0,-4,4,0],
    [-1650,0,0,-5,5],[792,0,0,0,-6]]), "sparse-endpoint recurrence")
a, p = symbols("a p")
conf = Matrix([[j*a**(j-1), a**(j-1), j*p**(j-1), p**(j-1)]
               for j in range(2,6)])
zero(conf.det() - a**3*p**3*(p-a)**4, "repeat confluent determinant")
print("exact anchored integrals: two basis identities, recurrence and repeat determinant")

count = 0
for j,k in [(1,4),(1,5),(2,5)]:
    for path in combinations(range(j,k+1),4):
        count += 1
        edges = tuple(zip(path,path[1:]))
        require((j,j+1) in edges or (k-1,k) in edges, "three-step end tap")
require(count == 7, "five-site path census")
print("exact five-site support: all seven length-three paths meet an extreme tap")
