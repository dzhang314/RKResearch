#!/usr/bin/env python3
"""Small polynomial checks, not a verification of the RK rank argument."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

x, t, c, g, r, A, C, E = sp.symbols("x t c g r A C E")


def check(lhs, rhs=0):
    assert sp.cancel(lhs - rhs) == 0, (sp.factor(lhs), rhs)


def sequence(m):
    v = [None]*m + [sp.S.One]
    for n in range(m, 1, -1):
        v[n-1] = v[n]*(g+r*n)/n
    return v


def delta(w):
    return w[1]*w[3]*w[4] - 3*w[2]**2*w[4] + 2*w[2]*w[3]**2


w = [None, *sp.symbols("w1:5")]
check(sp.Matrix([[w[j], w[j+1], w[j+1]/(j+1)] for j in range(1, 4)]).det(),
      -delta(w)/12)
check(delta([None, -t*A, C, -t*C, 0]), 2*C**3*t**2)
check(delta([None, -t*A, 0, C, -t*C]), A*C**2*t**2)
s = sequence(5)
check(delta([None]+[s[j+1]-t*s[j] for j in range(1, 5)]),
      -g*(g+4*r)*(g+5*r)**2*(t*r-1)**2/6000)


def minor(values):
    s = [None] + [sp.sympify(v) for v in values]
    return sp.Matrix([[s[n]-t*s[n-1], s[n]/n, s[n+1]/(n+1), s[n+1]/(n*(n+1))]
                      for n in range(2, 6)]).det(method="domain-ge")


v = sequence(6)
s = [(x-n*c)*v[n-1] for n in range(2, 8)]
check(minor(s), c**3*r*(g+4*r)*(g+5*r)**2*(g+6*r)**3*(t*r-1)*(c*g-c*r+r*x)/77760000)
for n in range(2, 7):
    check((n*s[n-2] - (g-r+n*r)*s[n-1]).subs(x, c*(r-g)/r))
check(minor([A, 0, C, E, 0, 0]), -C*E**3*t/288)
check(minor([A, 0, 0, C, E, 0]), A*C*E**2*t/1200)


def count(p):
    grades = [3, 6] + [2*k*k+k for k in range(3, p)]
    return (p+1)//2 + 1 + sum(p+1-2*d for d in grades if d <= p//2)


assert [count(p) for p in range(12, 21)] == [15, 18, 20, 23, 25, 28, 30, 33, 35]
assert count(256) == 1320
print("PASS: grade-five and grade-six interpolation minors; stage counts")
