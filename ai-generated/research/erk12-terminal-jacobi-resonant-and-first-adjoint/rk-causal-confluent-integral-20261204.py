#!/usr/bin/env python3
"""Exact rational polynomial checks of the causal integration determinant."""
from math import factorial, prod
import sympy as sp

def oriented_determinant(m):
    clock = sp.symbols(f"t0:{m + 1}")
    if m==4:
        clock=(sp.Integer(0),*clock[1:])
    x = sp.symbols("X")
    g0 = sp.Poly(prod(x - clock[i] for i in range(m)), x)
    antiderivatives = [(g0 * sp.Poly(x**k,x)).integrate().as_expr()
                      for k in range(m)]
    A = sp.Matrix([[F.subs(x,clock[0]) - F.subs(x,clock[j])
                    for j in range(1,m + 1)] for F in antiderivatives])
    expected = (sp.Rational((-1)**(m*(m+1)//2),factorial(2*m)) *
                prod((clock[j]-clock[i])**3 for i in range(m) for j in range(i+1,m)) *
                prod((clock[m]-clock[i])**2 for i in range(m)))
    actual = A.det(method="domain-ge")
    assert sp.Poly(actual-expected,*[z for z in clock if z.is_Symbol]).is_zero
    return actual
for m in range(1,5):
    oriented_determinant(m)
    print(f"m={m}: exact symbolic oriented determinant agrees.",flush=True)
