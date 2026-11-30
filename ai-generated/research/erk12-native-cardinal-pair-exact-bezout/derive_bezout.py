"""Regenerate exact integer Bezout data in the two fixed monic quotients."""
from functools import reduce
import json
from math import lcm
import sympy as sp

s,t = sp.symbols("s t")
def D(v):
    return v**5-330*v**4+300*132*v**3-120*132**2*v**2+20*132**3*v-132**4
q3 = s - 330
q2 = s*q3 + 300*132
q1 = s*q2 - 120*132**2
q0 = s*q1 + 20*132**3
h = sp.Poly(30*q0 + 20*q1*t + 15*q2*t**2 + 12*q3*t**3 + 10*t**4,s,t,domain=sp.ZZ)
ds,dt = (sp.Poly(D(v),s,t,domain=sp.ZZ) for v in (s,t))
pool = [(i,j) for i in range(5) for j in range(5)]
def axis_div(f, x, y, d):
    a = sp.Poly(f.as_expr(), x, domain=sp.ZZ[y])
    b = sp.Poly(d.as_expr(), x, domain=sp.ZZ[y])
    q,r = sp.div(a,b)
    return tuple(sp.Poly(u.as_expr(),s,t,domain=sp.ZZ) for u in (q,r))
def normal(f):
    return axis_div(axis_div(f,s,t,ds)[1],t,s,dt)[1]
# Domain ZZ; the exact quotient reductions only use leading 1.
reductions = {(i,j):normal(h.mul(sp.Poly(s**i*t**j,s,t))) for i,j in pool}
m = sp.Matrix([[reductions[k].coeff_monomial(s**i*t**j) for k in pool] for i,j in pool])
v = m.inv(method="DM").col(0)
den = lcm(*(int(x.q) for x in v))
assert den > 0
U = sp.Poly(sum(int(v[k]*den)*s**i*t**j for k,(i,j) in enumerate(pool)),s,t,domain=sp.ZZ)
# Exact divisibility at both axes, checked again independently by replay.py below.
V, remainder = axis_div(sp.Poly(den,s,t,domain=sp.ZZ) - U*h,s,t,ds)
W, residual = axis_div(remainder,t,s,dt)
assert residual.is_zero
assert U*h+V*ds+W*dt == sp.Poly(den,s,t,domain=sp.ZZ)
def terms(p):
    return [[i,j,int(a)] for (i,j),a in p.terms() if a]
data={"version":1,"target":den,"U":terms(U),"V":terms(V),"W":terms(W)}
with open("bezout-data.json","w") as out:
    json.dump(data,out,indent=2)
    out.write("\n")
print(f"exact Bezout cleared denominator digits={len(str(den))}; U/V/W = {[len(data[k]) for k in 'UVW']}")
print(f"largest coefficient digits {max(len(str(abs(c))) for k in 'UVW' for i,j,c in data[k])}")
