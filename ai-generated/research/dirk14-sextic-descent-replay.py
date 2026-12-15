#!/usr/bin/env python3
"""Exact symbolic arithmetic checks only, not a tableau or Lean certificate."""
from sympy import Rational, cancel, expand, symbols

x, j, y, d, a, b, c, alpha, beta, w, v = symbols('x j y d a b c alpha beta w v')
G = [0, 1, -27, 225, -825, 1485, -1287, 429]  # 429 times the monic model
assert sum(G) == 1
for k in range(2, 8):
    assert k*(k-1)*G[k] == (k-8)*(k+7)*G[k-1]
for s in range(6):
    assert sum(Rational(G[k], (k+s+1)*(k+s+2)) for k in range(1,8)) == 0

# Solve the two coefficient identities in the first descent symbolically.
r = [0, 1]
for k in range(2, 6):
    r.append(cancel((k-6)*(k+d)*r[k-1]/(y*k*(k-1))))
r.append(0)
q = [0] + [cancel((1+d/k)*r[k-1]-y*r[k]) for k in range(1,7)]
for k in range(1,7):
    assert cancel((k-6)*q[k] - 5*y*r[k]) == 0
for k in range(2,7):
    assert cancel(y*k*(k-1)*q[k] - (k-7)*(k+d)*q[k-1]) == 0
    R = a*(k-7)*(k+d) + y*(b*k+c)*(k-1)
    assert cancel((a*q[k]+(b+c/k)*q[k-1])*(k-7)*(k+d)-q[k]*R) == 0
for m in range(3):
    # R has degree m. Only the top two coefficients enter this comparison.
    R = j**m + (a*j**(m-1) if m else 0)
    comp = expand((j+d-1)*R-y*(j+7)*R.subs(j,j-1))
    assert comp.coeff(j,m+1) == 1-y
    assert expand(comp.subs(y,1)).coeff(j,m) == d+m-8

# Quartic descent: substitute the recurrence for r_j into both expressions for h.
tau = (2*alpha+beta)/4
ell = alpha*(j+1)+beta
hj = (j-5)*(j-6)*(j+d)/(j*(j-1)*ell)  # normalized by r_(j-1)
hp = (j-6)/(alpha*j+beta)
target = (w*j+v)*ell-(alpha+tau)*(j+d)*(alpha*j+beta)
residual = (j-5)*(w*j+v)*hp - j*(j-1)*(alpha+tau)*hj
assert cancel(residual*ell*(alpha*j+beta)/((j-5)*(j-6))-target) == 0
assert cancel(target.subs(j,-beta/alpha) - (alpha*v-w*beta)) == 0
print("PASS: terminal moments and ratios, sextic and quartic identities, degree comparison.")
