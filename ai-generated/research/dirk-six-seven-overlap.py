#!/usr/bin/env python3
"""Check the scalar identities of the overlap proof, not the rank argument."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

x, t, c, h, g, r, A, C, E = sp.symbols("x t c h g r A C E")


def check(lhs, rhs=0):
    assert sp.cancel(lhs - rhs) == 0, (sp.factor(lhs), rhs)


def sequence(gamma, delta):
    v = [None]*6 + [sp.S.One]
    for n in range(6, 1, -1):
        v[n-1] = v[n]*(gamma+delta*n)/n
    return v[1:]


def advance(z, primitive=False):
    return [sp.S.Zero] + [z[j]/(j+2 if primitive else 1) for j in range(5)]


p = [sp.S.One, sp.S.One, c, h, sp.S.Zero, sp.S.Zero]
xp = advance(p)
jp = advance(p, True)
rows = sp.Matrix([p, xp, jp, advance(xp), advance(xp, True), advance(jp, True)])
check(rows.det(method="domain-ge"), h*(18*h-9*c**2+c)/21600)
moments = sequence(12*c-sp.Rational(10, 3), sp.Rational(2, 3)-3*c)
for value in rows.subs(h, c*(9*c-1)/18)*sp.Matrix(moments):
    check(value)


def minor(values):
    s = [None] + [sp.sympify(v) for v in values]
    return sp.Matrix([[s[n]-t*s[n-1], s[n]/n, s[n+1]/(n+1), s[n+1]/(n*(n+1))]
                      for n in range(2, 6)]).det(method="domain-ge")


v = sequence(g, r)
s = [(x-n*c)*v[n-2] for n in range(2, 8)]
check(minor(s), c**3*r*(g+4*r)*(g+5*r)**2*(g+6*r)**3*(t*r-1)*(c*g-c*r+r*x)/77760000)
for n in range(2, 7):
    check((n*s[n-2] - (g-r+n*r)*s[n-1]).subs(x, c*(r-g)/r))
check(minor([A, 0, C, E, 0, 0]), -C*E**3*t/288)
check(minor([A, 0, 0, C, E, 0]), A*C*E**2*t/1200)

print("PASS: scalar descendant determinant and recurrence, regular and exceptional minors")

def floor(p):
    q = p//2
    ds = [3, 6] + [k*(2*k+1) for k in range(3, q+1)]
    return (p+1)//2+1+sum(p+1-2*d for d in ds if d <= q)

assert [floor(p) for p in range(12,21)] == [15,18,20,23,25,28,30,33,35]
assert floor(256) == 1320
print("PASS: cumulative stage-count arithmetic")
