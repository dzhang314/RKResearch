#!/usr/bin/env python3
"""Exact moment-model and coefficient signs for the guarded ERK12 pole."""
from sympy import Matrix, Poly, Rational as Q, cancel, expand, factor, integrate, symbols

a, f, y, A, z = symbols("a f y A z")

# Actual grade-five paid densities, with beta density y.
L = y*(y-a)**2/4


def primitive(q):
    return expand(integrate(y*q, y)/y)


J = primitive(L)
rows = ((y-f)*L, y*(y-f)*L, (y-f)*J, primitive(J))
mat = Matrix([[expand(r).coeff(y, j) for j in range(1, 6)] for r in rows])
m2 = a**2*(a-2*f)*(a**2+2*a*f-2*f**2)
m3 = a**3*f*(a**2-10*a*f+6*f**2)
m4 = -2*a**4*f**2*(7*a-4*f)
m5 = -10*a**5*f**2*(2*a-f)
m6 = -5*a**6*f**2*(5*a-2*f)
moments = [m2, m3, m4, m5, m6]
minors = [(-1)**i*factor(mat[:, [j for j in range(5) if j != i]].det())
          for i in range(5)]
ratio = cancel(minors[0]/m2)
assert ratio.is_number and ratio != 0
assert all(expand(u-ratio*v) == 0 for u, v in zip(minors, moments))
m1 = 20*m2-120*m3+300*m4-330*m5+132*m6
F = factor((m3-f*m2)/2)
assert F == -a**2*f**2*(5*a**2-6*a*f+2*f**2)
H = F-a*(m2-f*m1)

# The two Jacobi comparisons and the first-zero bound.
def D5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1


def D4(x):
    return 42*x**4-84*x**3+56*x**2-14*x+1


def L6(x):
    return 924*x**6-2772*x**5+3150*x**4-1680*x**3+420*x**2-42*x+1


assert expand(L6(y)-(7*y-Q(7, 2))*D5(y)+Q(5, 2)*D4(y)) == 0
assert expand(D5(y)-(2*y-1)*(66*(y*(1-y))**2-18*y*(1-y)+1)) == 0
assert Q(95, 24)**2 > 15 and 15*8**2 > 27**2  # d1>1/12,d2>1/4
upper = Q(17, 200)
target = 9-66*upper*(1-upper)
assert target > 0 and target**2 < 15         # d1<17/200
r = D4(y)/D5(y)
assert r.subs(y, 0) == -1 and r.diff(y).subs(y, 0) == -6
x = Q(1, 5)
assert ((r+1+6*y)/y**2).subs(y, x) == Q(6760, 357)

# Each entry below is an exact monomial coefficient after a/bounded-f
# substitutions, not a floating-point or discrete sign sample.
B = (1+12*A)*(1+4*A)
lo = Poly(cancel((-H+B*F).subs(a, -A)/A**2).subs(f, z+Q(1, 12)), A, z)
B = (12*a-1)*(4*a-1)
large = Poly(cancel((-H+B*F)/a**2).subs(a, A+Q(7, 4)), f)
hi = Poly(sum(v*(z+Q(1, 12))**j*(1+z)**(4-j)
              for (j,), v in large.terms()), A, z)
B = (1-5*a)*(1-4*a)
small = Poly(cancel((H-B*F)/a**3), a, f)
short = Poly(sum(v*(upper*A)**i*(1+A)**(5-i)*(z+Q(1, 5))**j*(1+z)**(4-j)
                 for (i, j), v in small.terms()), A, z)
for name, p in [("a<0", lo), ("a>2d5", hi), ("0<a<d1", short)]:
    assert not p.is_zero and all(c > 0 for c in p.coeffs())
    print(name, len(p.coeffs()), "strictly positive nonzero coefficients")
