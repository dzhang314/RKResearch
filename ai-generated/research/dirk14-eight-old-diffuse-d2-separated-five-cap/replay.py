"""Exact first four projected rows and impossible separated fifth."""
from math import prod
from sympy import QQ, expand, symbols
from sympy.polys.fields import field
from sympy.polys.rings import ring

F, r, a, b = field("r a b", QQ)
Z, O = F.zero, F.one
P, t = ring("t", F)


def ev(p, y):
    return sum((v*(y**i if i else O) for (i,), v in p.items()), Z)


def J(p):
    return sum((a*t**(i+1)/(i+1) for (i,), a in p.items()), P.zero)


def ip(xs, ys):
    return sum((v*prod((t-u)/(x-u) for u in xs if u != x)
                for x, v in zip(xs, ys)), P.zero)


def isdiv(a, b):
    q, rem = divmod(a, b)
    assert not rem
    return q


def integration_and_square():
    u, v, f0, g0, k0, c0, c1, c2, h0, h1, h2 = symbols(
        "u v f g k c0 c1 c2 h0 h1 h2"
    )
    h = u*(h0+h1*u+h2*u*u)
    c = u*(u**3+c2*u*u+c1*u+c0)
    F = f0+g0*u
    from sympy import Poly

    def primitive(P):
        return sum(x*u**(i+1)/(i+1) for (i,), x in Poly(P, u).terms())

    E = primitive(h)
    phi = E+h*F-k0*c
    lhs = (1-g0)*(-primitive(E))-F*E+k0*primitive(c)+primitive(phi)
    assert expand(lhs) == 0
    R, Q = symbols("R Q")
    lhs = k0*(k0+v*(F+R)+v*v*Q)+v*(k0*(F-R)+v*(F*F-k0*Q))
    assert expand(lhs-(k0+v*F)**2) == 0
    print("Exact integration-by-parts and fourth-contact square, with no alpha division.", flush=True)


integration_and_square()
c = 1-a-b
H = (a*t+b*t*t+c*t**3)/6
G = J(H)
g1 = -6*ev(G, O)
gr = -ev(G, r)/ev(H, r)
g = (gr-g1)/(r-1)
f = g1-g
F0 = f+g*t
k = c*(O/4+g)/6
z = -a*f/(6*k*r)
C = t*(t-1)*(t-r)*(t-z)
assert G+H*F0 == k*C
print("The true first-mark cubic quotient recovers the third clock rationally.", flush=True)

D = 6*a*a+6*a*b-6*a+b*b
A = 9*a*a+9*a*b-9*a+2*b*b
B = 24*a*a+24*a*b-24*a+5*b*b
hr, hz = ev(H, r), ev(H, z)
assert -186624*k*k*hr*hz == r*c*A*a*a*z
xs = [O, r, z]
hs = [O/6, hr, hz]
b0 = -J(G)
b1 = ip(xs, [-ev(b0, u)/h for u, h in zip(xs, hs)])
M = isdiv(b0+H*b1, C)
assert k*b1-F0*M == k*t*(a*b-D*t)/(10*A)
print("Exact direct fourth condition, including the polar slope, and the A guard.", flush=True)

w = a*b/D
theta = -k/ev(F0, w)
L = H+theta*C
hw = ev(L, w)
assert 72*ev(F0, w)*D**4*hw == -A*B*a**3*b*b
P5 = (t-w)*C
L1 = t*L-theta*P5
p0, q0 = J(J(L)), J(J(L1))
xs.append(w); hs.append(hw)
mu = ip(xs, [ev(p0, x)/h for x,h in zip(xs,hs)])
nu = ip(xs, [ev(q0, x)/h for x,h in zip(xs,hs)])
exact = isdiv(q0*mu-p0*nu, t*t*P5*(t-w)**2)
assert exact == -theta*D*D/(60*A*B)
print("Exact fifth original marked determinant and B guard; only chronological collisions remain.", flush=True)
