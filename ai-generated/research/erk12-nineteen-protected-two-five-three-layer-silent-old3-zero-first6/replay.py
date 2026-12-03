#!/usr/bin/env python3
"""Exact first-clean6, old3-zero, corrected-silent physical coincidence gates."""
import sympy as s

X, a, b, L = s.symbols("X a b L")
P = 10*X**2 - 12*X + 3
D = L*P
at = lambda z: D.subs(X,z)
B = s.interpolate([(0,a*a),(a,a*a/2),
                   (b,(a*a*(at(b)+b*b/2)-b**4/4)/at(b))],X)
T = s.interpolate([(0,-a*a/2),(a,0),
                   (b,-a*a*(at(b)+b*b/2)/(2*at(b)))],X)
m1 = D+X**2/2
m2 = X**3/3 + (a-X/3)*D
m3 = X**4/4 + B*D
S = m3-(a+b)*m2+a*b*m1
U = (b*m1-m2)/(a*(b-a))
V = (m2-a*m1)/(b*(b-a))
M = U*a*at(a)+V*b*at(b)-T*D
L0 = -a*a/(2*P.subs(X,a))
early = at(b)-b*b+3*a*b/2
P0 = 10*a*a-8*a+2
assert s.factor(early.subs(L,L0) -
                3*(a-b)*(P0*b-a)/(2*P.subs(X,a))) == 0
assert s.discriminant(P0,a) == -16

def evaluate(r, aa, bb, ll, xx=None):
    vals = {a:aa,b:bb,L:ll}
    if xx is not None:
        vals[X] = xx
    return s.factor(r.subs(vals,simultaneous=True))

rat = s.Rational
assert s.factor(S.subs({a:1,b:rat(1,4),L:-rat(1,2)})) == (
    X*(X-1)*(4*X-1)*(5*X-2)/20)
assert evaluate(M,1,rat(1,4),-rat(1,2),rat(2,5)) == -rat(81,2500)
assert s.factor(early.subs({b:1,L:L0}) * P.subs(X,a)
                - 3*(a-1)*(2*a-1)*(5*a-2)/2) == 0
assert evaluate(S,rat(2,5),1,rat(2,5)) == -X*(X-1)**2*(5*X-2)/4
assert evaluate(S,rat(1,2),1,rat(1,4)) == -X*(X-1)*(2*X-1)*(4*X-3)/8
assert evaluate(M,rat(1,2),1,rat(1,4),rat(3,4)) == -rat(9,512)

def x_one(r):
    return s.factor(r.subs({X:1,L:L0}).subs(b,a/P0))

snum,sden = s.fraction(x_one(S))
mnum,mden = s.fraction(x_one(M))
base = (a-1)*(2*a-1)*(5*a-2)**2
den = (5*a*a-4*a+1)*(10*a*a-12*a+3)*(15*a*a-12*a+2)
assert s.factor(snum+base*(40*a**3-57*a*a+24*a-3)) == 0
assert s.factor(mnum+a*a*base*(10*a-3)) == 0
assert s.factor(sden-8*den) == s.factor(mden-4*den) == 0
assert s.Poly(s.gcd(snum,mnum),a).monic() == s.Poly(base,a).monic()
assert all((a/P0).subs(a,aa)==1 for aa in (rat(1,2),rat(2,5)))
print("clean6 actual raw2/raw4 coincidences excluded; raw5 gate gcd (a-1)(2a-1)(5a-2)^2")
