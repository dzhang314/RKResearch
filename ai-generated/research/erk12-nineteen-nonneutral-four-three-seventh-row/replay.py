#!/usr/bin/env python3
"""Replay the compensated seventh-row algebra over the rationals."""
import sympy as s

S, z, v, k = s.symbols("S z v k")
H = S**2 * (2-S)
u6, D6 = S**2 * (S-1)/3, S**2 * (S-1)/6
W6 = -2*D6 + S**2*(S-1)*(S-2)
assert s.expand(W6-S**2*(S-1)*(3*S-7)/3) == 0
assert s.cancel((5*(u6+8*D6-S**5/5)+W6)/H-(S**2+S-3)) == 0
W5 = -(4+k)/3
assert s.expand((4-2*k)/3+16*(4+k)/12-32/s.Integer(5)-3*k/5+W5/5) == 0

m = (z-2)*(v+z**2*(z-2))/(4*S*(S-1)*(S-2))
D = (z**3-v)/3-(z**2-v)/2-(S**2-S)*m
u = (z**2-v)/2-D-S*m
n = ((1-z)*v-u+2*D-H*m)/(4+k)
W = (1-z)*v-u+(S-2)*H*m
assert s.cancel(W-(-2*D+(4+k)*n+(S-1)*H*m)) == 0
out = u+8*D+S**4*m-z**5/5+W/5-(z**2+z-3)*v/5
assert s.cancel(out+(z-S)*(z-2)*(v+z**2*(z-2))/5) == 0
for j in (0, 1, 2):
    vv = j*j*(2-j) if j != 2 else v
    assert s.cancel(m.subs({z:j,v:vv})) == 0
    assert s.cancel(n.subs({z:j,v:vv})) == 0
    if j != 2:
        assert s.cancel(D.subs({z:j,v:vv})) == s.cancel(u.subs({z:j,v:vv})) == 0
    else:
        assert s.cancel(D.subs(z,2)/2-(4+v)/12) == 0
        assert s.cancel(u.subs(z,2)-(4-2*v)/3) == 0
assert s.cancel(m.subs({z:S,v:H})) == 0
assert s.cancel(u.subs({z:S,v:H})-u6) == s.cancel(D.subs({z:S,v:H})-D6) == 0
assert s.cancel(n.subs({z:S,v:H})-S**2*(S-1)*(S-2)/(4+k)) == 0
assert s.cancel(W.subs(v,z**2*(2-z))-z**2*(z-1)*(3*z-7)/3) == 0
print("compensated seventh row: equations, singular slots, and harmonic repeat passed")
