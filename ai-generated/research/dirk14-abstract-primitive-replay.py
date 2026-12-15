#!/usr/bin/env python3
"""Scalar equalities in the abstract primitive obstruction, not a tableau certificate."""
from sympy import cancel, expand, symbols

j, y, d, n, a, b, c, alpha, beta, w, v, D, h1, h2, S, E, z = symbols(
    'j y d n a b c alpha beta w v D h1 h2 S E z')

# Newton top two comparisons in the monic basis H_j through H_(j-2).
rho = (S+h1)/(j+D-1)
coef = h2/(j+D) - (S+h1)*h1/(j+D-1) + (E-h2+(S+h1)*h1)/(j+D-2)
assert cancel(h1/(j+D) - (S+h1)/(j+D-1) - (-S-rho)/(j+D)) == 0
target = S*S - 2*E + 2*h2 - h1*h1 - (j+D-1)*rho*rho
assert cancel((coef - (E+S*rho)/(j+D)) * (j+D)*(j+D-2) + target) == 0
N = j+D-1
assert cancel((N*rho*rho+z*z-(N+1)*((N*rho+z)/(N+1))**2)*(N+1) - N*(rho-z)**2) == 0

# First descent: compare coefficient recurrences, including both endpoints.
r = [1]
for k in range(1, 6):
    r.append(cancel((k-6)*(k+d)*r[k-1]/(y*k*k)))
r.append(0)
q = [-y] + [cancel((1+d/k)*r[k-1]-y*r[k]) for k in range(1,7)]
for k in range(7):
    assert cancel((k-6)*q[k] - 6*y*r[k]) == 0
    if k == 0:
        continue
    assert cancel(y*k*k*q[k] - (k-7)*(k+d)*q[k-1]) == 0
    assert cancel(((k-7)*q[k-1]/k - y*q[k]).subs(d,0)) == 0

# Repeat descent with n=4,5. Normalize by Q_(j-1) and avoid dividing
# by alpha+tau, which could a priori vanish.
tau = (alpha+beta)/n
ell = alpha*(j+1)+beta
hj = (j-n)*(j-n-1)*(j+d)/(y*j*j*ell)
hp = (j-n-1)/(alpha*j+beta)
target = y*(w*j+v)*ell-(alpha+tau)*(j+d)*(alpha*j+beta)
residual = (j-n)*(w*j+v)*hp - j*j*(alpha+tau)*hj
assert cancel(residual*y*ell*(alpha*j+beta)/((j-n)*(j-n-1))-target) == 0
assert cancel(target.subs(j,-beta/alpha) - y*(alpha*v-w*beta)) == 0
assert expand(target).as_poly(j).degree() <= 2
assert cancel(target.subs({alpha:0,w:beta/(n*y),v:d*beta/(n*y)})) == 0
assert cancel(((j-n-1)/j) / ((j-n-1)*(j+d)/(y*j*j)) - y*j/(j+d)) == 0
print("PASS: scalar Newton equations, sextic recurrence and repeated descent.")
