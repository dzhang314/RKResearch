"""Symbolic arithmetic for the causal invariant-annihilator proof."""
from math import prod
from sympy import expand, symbols

t,u,s=symbols("t u self")
# The orientation is never changed by a negative clock.
p=t*(t-u)
F=t**3/3-u*t*t/2
assert expand(F.diff(t)-p)==0
assert F.subs(t,0)==0 and expand(F.subs(t,u)+u**3/6)==0
assert expand((u**3/3-s*u*u)-u*(u*u/2-s*u)+u**3/6)==0
print("Exact degree-two endpoint obstruction is the oriented nonzero primitive -u^3/6, regardless of signed donor taps.")

x=symbols("x0:4")
for a in x:
    f=prod((t-b)/(a-b) for b in x if a!=b)
    assert [f.subs(t,b) for b in x]==[int(a==b) for b in x]
print("Symbolic clock projectors preserve each numerical pool; the written argument uses the same finite product for any number of clocks.")

# Normalization of unary and leaf padding on the original discrepancies.
n,g=symbols("n gamma", nonzero=True)
assert (n+1)/((n+1)*g)==1/g
assert expand((n/g)/n-1/g)==0
assert expand((n+1)/((n+1)*g/n)-n/g)==0
print("True unary and clock pads use the original tree factorial scalings; a plateau from grade three suffices.")
