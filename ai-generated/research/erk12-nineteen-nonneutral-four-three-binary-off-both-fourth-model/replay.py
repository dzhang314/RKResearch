#!/usr/bin/env python3
"""Replay the model-fourth nonvanishing at every fixed orientation."""
from itertools import permutations
from math import prod
import sympy as s

T, X, A, B, D, U, V = s.symbols("T X A B D U V")
P = lambda x: x**3 - A*x**2 + B*x - D
C = T**3*P(X) - P(T)*X**2*(2*T-X)
F = 12*T**3 - 8*A*T**2 + 6*B*T - 5*D
H = 16*A*T**2 - 21*B*T + 22*D
assert s.expand(P(2*T) + 4*P(T) - F) == 0
assert s.expand(C-(X-T)*((T**3+P(T))*X**2+(T*D-T*T*B)*X+T*T*D)) == 0
assert s.expand((3*U-7)*(V-2)**2-(3*V-7)*(U-2)**2-(V-U)*(16-7*(U+V)+3*U*V)) == 0
assert s.expand(3*(16*(T**3+P(T))-7*T*B+10*D)-8*F-H) == 0

for prime, expected in {
    1373: (562, 562, 821, 22, 22, 236),
    491: (158, 158, 147, 468, 468, 174),
}.items():
    poly = lambda expr: s.Poly(expr, T, modulus=prime)
    d5 = poly(132*T**5-330*T**4+300*T**3-120*T**2+20*T-1)
    roots = [i for i in range(prime) if not d5.eval(i)]
    assert d5.degree() == len(roots) == 5
    values = []
    for a, e in permutations(roots, 2):
        p = prod(poly(T-i) for i in roots if i not in (a,e))
        c2,c1,c0 = (p.nth(j) for j in (2,1,0))
        f = poly(12*T**3+8*c2*T**2+6*c1*T+5*c0)
        h = poly(-16*c2*T**2-21*c1*T-22*c0)
        c = lambda z: poly(T**3*p.eval(z))-p*poly(z*z*(2*T-z))
        ca, ce = c(a), c(e)
        assert (f.degree(),h.degree(),ca.degree(),ce.degree()) == (3,2,4,4)
        vals = (f.eval(a),f.eval(e),f.resultant(h),f.resultant(ca),f.resultant(ce),h.LC())
        assert all(int(v) % prime for v in vals)
        values.append(vals)
    assert len(values) == 20
    products = tuple(prod(int(x) for x in col)%prime for col in zip(*values))
    assert products == expected
    print(prime, "all 20 orientations:", products)
