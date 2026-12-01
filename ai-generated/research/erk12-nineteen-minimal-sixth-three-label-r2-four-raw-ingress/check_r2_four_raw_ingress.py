#!/usr/bin/env python3
"""Exact scalar receipts for the additional raw opening at the invariant quartic cut."""

import sympy as s

x, p, y, amplitude, tap = s.symbols("x p y amplitude tap")
geom = [tap*amplitude*p**k for k in (1,2,3)]
assert s.expand(geom[1]**2-geom[0]*geom[2]) == 0
honest = [y**(k+1)/s.Integer(k+1) for k in (1,2,3)]
assert s.expand(honest[1]**2-honest[0]*honest[2]+y**6/72) == 0
F = x*(x-y)*(x-y/2)
assert s.expand(s.integrate(F,(x,0,p))-p**2*(p-y)**2/4) == 0
print("four-raw ERK12 opening: signed geometric failure and exact early cubic kernel PASS")
