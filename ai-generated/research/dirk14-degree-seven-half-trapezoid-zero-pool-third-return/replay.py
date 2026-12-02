#!/usr/bin/env python3
"""Exact original return comparisons in the localized zero-pool repeat case."""
from sympy import Poly, QQ, Rational as Q, cancel, prod, symbols

x, t, q, r = symbols("x t q r")
D = r**2-4*r+1
E = 5*r**2-14*r+5
F = r**2-3*r+1
z = -r*(r+1)/D
hz = r**3*(r-2)*(r+1)**2*E/(6*D**4)
hr = r**3*(2-r)/(6*(2*r-1))


def eq(a, b):
    assert cancel(a-b) == 0


def card(sites):
    return [prod((x-v)/(u-v) for v in sites if u != v) for u in sites]


def at(p, i):
    return Poly(p, x).nth(i)


def J(p, c):
    return sum(a*c**(i+1)/(i+1) for (i,), a in Poly(p,x).terms())


def dot(a, b):
    return sum(u*v for u,v in zip(a,b))


def fit(sites, values):
    return cancel(dot(card(sites), values)).subs(x, t)


sites = [0, 1, r, z]
h = [0, Q(1,6), hr, hz]
early = [
    [Q(1,2), Q(1,2), 0, 0],
    [cancel(J(p,r)+hr*at(p,2)) for p in card(sites[:-1])] + [0],
    [cancel(J(p,z)+hz*(at(p,2)+Q(3,2)*at(p,3))) for p in card(sites)],
]
for c,a,height in zip(sites[1:], early, h[1:]):
    for i,K in enumerate((0,0,1,Q(3,2))):
        eq(dot(a,[v**i for v in sites]),c**(i+1)/(i+1)+height*K)
T4 = fit([1,r], [
    cancel((dot(a,[v**4 for v in sites])-c**5/5)/height)
    for c,a,height in zip(sites[1:3], early[:2], h[1:3])
])
eq((dot(early[2],[v**4 for v in sites])-z**5/5)/hz,T4.subs(t,z))
R0 = fit([1,r], [cancel(dot(a,h)/height) for a,height in zip(early[:2],h[1:3])])
eq(dot(early[2],h)/hz,R0.subs(t,z))
R1 = fit([1,r,z], [
    cancel(dot(a,[v*w for v,w in zip(sites,h)])/height)
    for a,height in zip(early,h[1:])
])
print("Exact normalized early rows, scalar quartic and both true mark calibrations.", flush=True)

# Actual q_a is a trapezoid. For the off trapezoid retapped at 1,
# undoing its retap gives the cardinal tap at q_a.
k = 1/(6*q*(1-q))
eq(q/2*q**2-q**3/3,q**3/6)
eq(J(card([0,q,1])[1],1),k)
ell = (1-2*q)/12
eq(Q(1,4)-k*(q-q**3),ell)
bq = cancel(T4.subs(t,q)/6-k*(q-q**4))

# The top-coefficient of the interpolation remainder is the cofactor sum.
# A+B*x in the five-site kernel explains the actual cubic/quartic outputs.
C4 = prod(x-u for u in sites)
C5 = C4*(x-q)
chi = q+1+r+z
K = QQ.frac_field(q,r)
def remtop(p,c,n):
    return Poly(p,x,domain=K).rem(Poly(c,x,domain=K)).nth(n)

for j in range(6):
    eq(remtop(x**j,C5,4),(0,0,0,0,1,chi)[j])
Cq = C4.subs(x,q)
eq(k*Cq,-(q-r)*(q-z)/6)
return_S = cancel(bq-ell*(1+r+z)-k*Cq)
eq(return_S,-(2*q*(r-1)**2*D+r*(r+1)*(3*r**2-7*r+3))/(20*(r-2)*D))
qa = cancel(z*(3*r**2-7*r+3)/(2*(r-1)**2))
eq(return_S.subs(q,qa),0)
eq(qa-z,-r*(r+1)*F/(2*(r-1)**2*D))
print("Exact return projection of S, D3 and D4 fixes q; its F=0 case is q=z.", flush=True)

# In the true centered input both physical q entries are zero.
G = cancel(dot(card(sites),[6*u for u in h]))
eq(at(G,0),0)
a1,a2 = (at(G,i) for i in (2,3))
eq(remtop(G,C4,3),a2)
eq(remtop(x*G,C4,3),a1+a2*(1+r+z))
lhs = -(q-r)*(q-z)*a2/6 + ell*(a1+a2*(1+r+z-q))
eq(cancel((bq*a2+ell*(a1-q*a2)-lhs).subs(q,qa)),0)
eq(k*q*(q-1),-Q(1,6))
rhs = R1.subs(t,q)-q*R0.subs(t,q)-Q(1,6)
center = cancel(lhs.subs(q,qa))-cancel(rhs.subs(q,qa))
eq(center,r**2*(r-2)*(r+1)**2*(2*r-1)*F**2/(2*(r-1)**4*D**2*E))
print("Exact original centered return residual: only the already-forbidden q=z can vanish.", flush=True)
