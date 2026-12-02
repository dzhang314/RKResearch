#!/usr/bin/env python3
"""Exact scalar identities for all three literal first-five cases."""
import sympy as p

s, v, t = p.symbols("s v t")
x = s*s*(3-2*s)/2
y = s*s/2-x
assert p.expand(p.Rational(2, 3)*x+y-s**3/3) == 0
assert p.expand(4*(x/2+y-s**4/4)+s*s*(s-1)**2) == 0

y = (s*s*(2*s-3)+v)/3
x = (s*s-v)/2-y
q = p.Rational(9, 8)*x + p.Rational(9, 4)*y - (s**4-v)/4
assert p.expand(16*q.subs(v, 0)+s*s*(2*s-3)**2) == 0
assert p.expand(16*q.subs(s, 1)-(v-1)) == 0
assert (x.subs({s: 0, v: 0}), y.subs({s: 0, v: 0})) == (0, 0)
assert (x.subs({s: p.Rational(3, 2), v: 0}),
        y.subs({s: p.Rational(3, 2), v: 0})) == (p.Rational(9, 8), 0)
assert (x.subs({s: 1, v: 1}), y.subs({s: 1, v: 1})) == (0, 0)

r = 3*t/2
cubic = p.Rational(3, 2)*r*(r-t)
quartic = r**3-p.Rational(9, 8)*t*t*r
assert p.expand(quartic-p.Rational(5, 4)*t*cubic) == 9*t**3/32
d, d2, d3 = p.symbols("d d2 d3")
vv = -t*(d-d2)/2
assert p.cancel(d*d - d2*d - (t*d3/d2)*vv -
                (d-d2)*(d-d3)).subs(d2, -t*t/2).simplify() == 0

print("EXACT invariant-two first-five: S²(S−1)²; S²(2S−3)²; V−1; 9θ³/32")
