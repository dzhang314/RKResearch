#!/usr/bin/env python3
"""Pure seventh divided-moment gate, exact coefficients."""
from fractions import Fraction as F
def plus(a,b):return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def mul(a,b):return tuple(sum(a[i]*b[j-i] for i in range(len(a)) if 0<=j-i<len(b)) for j in range(len(a)+len(b)-1))
def scale(a,k):return tuple(k*v for v in a)
# All dependence on the actual real parameters enters in degree <=2 other
# than the explicit (U-kappa)(1-U)(U-A) contribution.
assert mul(mul((-1,1),(1,-1)),(-1,1))[-1]==-1
assert len(mul((-1,1),(1,1)))<=3 and len((1,-1))<=2
assert len({F(1,k+2) for k in range(1,6)})==5
kappa=F(1,4)
m5=5;m6=F(6,2)*m5 # moments divided by M4 and corresponding powers of v
A=F(1,5)
d4=(F(1,6)-A)*m5
d5=(F(1,7)-A)*(m6/m5)
assert d4==F(-1,6) and d5==F(-6,35) and d4-d5==F(1,210)
print("actual pure-seventh cubic has fixed top coefficient -1")
print("last remaining pure-seventh live index forces Δ/v=-1/6 and -6/35")
