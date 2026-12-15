#!/usr/bin/env python3
"""Exact scalar replay only. Does not replace the triangular-rank proof."""
from math import prod
from itertools import combinations
from sympy import Matrix, Rational, cancel, expand, symbols

j, t, y, d, n, a, b, c, alpha, beta, w, v, D, h1, h2, S, E, z = symbols(
    'j t y d n a b c alpha beta w v D h1 h2 S E z')

# Expansion of the determinant of the x-weighted six-dimensional Gram.
H = Matrix(6,6,lambda i,l: Rational(1,i+l+2))
assert H.det() == Rational(prod((l-i)**2 for i,l in combinations(range(6),2)),
                            prod(i+l+2 for i in range(6) for l in range(6)))

# Newton coefficient equations and the square-zero difference.
rho = (S+h1)/(j+D-1)
coef = h2/(j+D) - (S+h1)*h1/(j+D-1) + (E-h2+(S+h1)*h1)/(j+D-2)
assert cancel(h1/(j+D) - (S+h1)/(j+D-1) - (-S-rho)/(j+D)) == 0
target = S*S - 2*E + 2*h2 - h1*h1 - (j+D-1)*rho*rho
assert cancel((coef - (E+S*rho)/(j+D)) * (j+D)*(j+D-2) + target) == 0
N = j+D-1
assert cancel((N*rho*rho+z*z-(N+1)*((N*rho+z)/(N+1))**2)*(N+1) - N*(rho-z)**2) == 0

for shift in (0,1):
    r = [1]
    for k in range(1, 6):
        r.append(cancel((k-6)*(k+d)*r[k-1]/(y*k*(k+shift))))
    r.append(0)
    q = [-y] + [cancel((k+d)*r[k-1]/(k+shift)-y*r[k]) for k in range(1,7)]
    for k in range(7):
        assert cancel((k-6)*q[k] - 6*y*r[k]) == 0
        if k == 0:
            continue
        assert cancel(y*k*(k+shift)*q[k] - (k-7)*(k+d)*q[k-1]) == 0
        assert cancel(((k-7)*q[k-1]/(k+shift)-y*q[k]).subs(d,0)) == 0

# Repeated descent. Normalize by Q_(j-1) and avoid division by alpha+tau.
tau = (alpha*(1+t)+beta)/n
ell = alpha*(j+1+t)+beta
hj = (j-n)*(j-n-1)*(j+d)/(y*j*(j+t)*ell)
hp = (j-n-1)/(alpha*(j+t)+beta)
target = y*(w*(j+t)+v)*ell-(alpha+tau)*(j+d)*(alpha*(j+t)+beta)
residual = (j-n)*(w*(j+t)+v)*hp - j*(j+t)*(alpha+tau)*hj
assert cancel(residual*y*ell*(alpha*(j+t)+beta)/((j-n)*(j-n-1))-target) == 0
assert cancel(target.subs(j,-t-beta/alpha) - y*(alpha*v-w*beta)) == 0
assert expand(target).as_poly(j).degree() <= 2
assert cancel(target.subs({alpha:0,w:beta/(n*y),v:(d-t)*beta/(n*y)})) == 0
assert cancel(((j-n-1)/(j+t)) / ((j-n-1)*(j+d)/(y*j*(j+t))) - y*j/(j+d)) == 0

def words(p, second):
    q, v = p//2, p-1-p//2
    ds = [3,second] + [k*(2*k+1) for k in range(3,q+1)]
    paired = sum(p+1-2*i for i in ds if i<=q)
    assert paired == sum(max(m-i+1,0) for m in (q,v) for i in ds)
    return (p+1)//2 + 1 + paired

for p in range(4,257):
    assert words(p,8)-words(p,10)==min(4,max(0,p-15))
for p in [*range(12,21),256]:
    print(p, words(p,10), words(p,8), words(p,8)+1)

def H(r):
    thresholds = [3,8] + [k*(2*k+1) for k in range(3,r+1)]
    return sum(max(r+1-d,0) for d in thresholds)

assert (H(128), H(127)) == (597, 590)
for p, bound in [(16,23),(18,28),(20,33),(256,1318)]:
    q, v = p//2, p-1-p//2
    assert H(q)+H(v)+q+3 == words(p,8)+2 == bound
