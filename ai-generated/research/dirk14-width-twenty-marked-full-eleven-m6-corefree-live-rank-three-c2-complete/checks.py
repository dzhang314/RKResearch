#!/usr/bin/env python3
"""Exact quadratic reweight check for six selected live-head nodes."""
import itertools
import sys
import sympy as sp

mode = sys.argv[1] if len(sys.argv) > 1 else "standard"
assert mode in ("standard", "direct")
s = sp.symbols("s")
if mode == "standard":
    m = [sp.Integer(1)]
    for k in range(1, 8):
        m.append(sp.cancel(m[-1] * sp.Rational(k + 1, 1) / (k + 1 - s)))
else:
    m = [sp.sympify(sp.prod(range(2, k + 2))) /
         sp.prod(j - s for j in range(2, k + 2)) for k in range(8)]

M = [[m[i+j] for j in range(3)] for i in range(3)]
v = [sp.Rational(1, i+2) for i in range(3)]
row = [m[3+j] for j in range(3)]
target = sp.Rational(1, 5)

def det_direct(A):
    n = len(A)
    out = 0
    for p in itertools.permutations(range(n)):
        sign = (-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        out += sign * sp.prod(A[i][p[i]] for i in range(n))
    return sp.factor(out)

if mode == "standard":
    det = sp.factor(sp.Matrix(M).det())
    coeff = sp.Matrix(M).inv() * sp.Matrix(v)
    residual = sp.factor((sp.Matrix([row]) * coeff)[0] - target)
else:
    det = det_direct(M)
    block = [M[i] + [v[i]] for i in range(3)] + [row + [target]]
    residual = sp.factor(-det_direct(block) / det)

assert sp.cancel(det - 24*s**2*(s-1) /
    ((s-5)*(s-4)**2*(s-3)**3*(s-2)**3)) == 0
assert sp.cancel(residual + s*(s-1)*(s+1) /
    (5*(s-6)*(s-5)*(s-4))) == 0
assert all(sp.cancel(m[k].subs(s, -1) - sp.Rational(2, k+2)) == 0
           for k in range(8))
print("Quadratic reweight determinant: 24 s^2 (s-1) / ((s-5)(s-4)^2(s-3)^3(s-2)^3).")
print("Fourth scalar equation residual: -s(s-1)(s+1) / (5(s-6)(s-5)(s-4)).")
print("At s=-1, all normalized moments through degree seven are 2/(k+2).")
