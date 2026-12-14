"""Exact scalar certificate for the order-ten non-Lobatto leaf; SymPy."""
from sympy import Poly, symbols, div, resultant, subresultants, gcd

p, q, X, T = symbols("p q X T")
A = lambda z: 462*z**5 - 1050*z**4 + 840*z**3 - 280*z**2 + 35*z - 1
B = lambda z: 126*z**4 - 224*z**3 + 126*z**2 - 24*z + 1
U = X**2 * (X-p)**2
W = (1-X)**2 * (X-q)**2


def I(poly, x=X, prime=None):
    poly = Poly(poly, x)
    if prime is None:
        return sum(a/(j+1) for (j,), a in poly.terms())
    return sum(a*pow(j+1, -1, prime) for (j,), a in poly.terms())


D, rem = div(A(q)*B(p)-A(p)*B(q), q-p, q)
assert rem == 0 and resultant(A(X), B(X), X) == 964197696
JU = sum(a*X**(j+1)/(j+1) for (j,), a in Poly(U, X).terms())
H = Poly(12600 * I(JU*W), q, p).as_expr()
assert H == (70*p**2*q**2-80*p**2*q+25*p**2-60*p*q**2
             +75*p*q-25*p+15*q**2-20*q+7)
P = Poly(resultant(D, H, q), p, domain="ZZ").primitive()[1]
if P.LC() < 0:
    P = -P
assert (P.degree(), P.LC(), P.TC()) == (16, 81712890000, 5349)
mod107 = Poly(P, p, modulus=107).monic()
x107 = Poly(p, p, modulus=107)


def powmod(poly, n, modulus):
    one = Poly(1, *poly.gens, domain=poly.domain)
    while n:
        if n & 1:
            one = one * poly % modulus
        poly = poly**2 % modulus
        n >>= 1
    return one


u = x107
for j in range(16):
    u = powmod(u, 107, mod107)
    if j == 7:
        assert gcd(u-x107, mod107).degree() == 0
assert u == x107
# Irreducibility criterion: 16 has only the prime divisor 2.
linear = Poly(subresultants(D, H, q)[-2], q)
assert linear.degree() == 1
d, n = (Poly(linear.nth(j), p) for j in (1, 0))
assert gcd(d, P).degree() == 0
print("degree-16 pencil resultant, irreducible at 107; q rational in p")

ell, p0, q0 = 29, 17, 26
reduce = lambda expr, z=X: Poly(expr, z, modulus=ell)
assert P.LC() % ell == 2 and P.eval(p0) % ell == 0
assert P.diff().eval(p0) % ell == 21
assert B(p0) % ell == 8 and d.eval(p0) % ell == 8
assert (d.eval(p0)*q0+n.eval(p0)) % ell == 0
assert H.subs({p:p0,q:q0}) % ell == 0
F = int(I((U*W).subs({p:p0,q:q0}), prime=ell)) % ell
G = int(I((X*U*W).subs({p:p0,q:q0}), prime=ell)) % ell
g = G*pow(F,-1,ell) % ell
t = p0*pow(2,-1,ell) % ell
assert (F, G, g, t) == (22, 10, 11, 23)
Q5 = reduce(A(X)*B(p0)-A(p0)*B(X)).monic()
assert Q5.eval(0) != 0 and Q5.eval(1) != 0
S = Q5.exquo(reduce((X-p0)*(X-q0)))
assert S.as_expr() == X**3-13*X**2+5*X+10
assert all(S.eval(i)!=0 for i in range(ell))
assert len({0, 1, p0, q0, g, t}) == 6
a = -4*pow(int(S.eval(p0)),-1,ell) % ell
b = (1-a*S.eval(t))*pow(t*(t-p0)*(t-g),-1,ell) % ell
R = a*S+b*reduce(X*(X-p0)*(X-g))
assert (a,b) == (28,17)
quot, rem = div(Q5.as_expr().subs(X,T)-Q5.as_expr(), T-X, T)
assert rem == 0
M = reduce(I((1-T)*quot, x=T, prime=ell))
res = reduce(X*(1+q0-2*X))*R*M % S
assert res.as_expr() == 9*X**2-9*X+6
print("irreducible cubic at 29, genuine seam g=11, final remainder 9*X^2-9*X+6")

# Optional sharper scope of the scalar relaxation only: its live clock
# splitting field has degree 96 and all six quadrature weights are nonzero.
assert int(I(Q5.as_expr(), prime=ell)) % ell == 23
ell, p0, q0 = 37, 11, 15
assert P.LC() % ell == 18 and P.eval(p0) % ell == 0
assert P.diff().eval(p0) % ell == 18
assert B(p0) % ell == 20 and d.eval(p0)%ell == 33
assert (d.eval(p0)*q0+n.eval(p0)) % ell == 0
Q5 = reduce(A(X)*B(p0)-A(p0)*B(X)).monic()
S = Q5.exquo(reduce((X-p0)*(X-q0)))
disc = int(S.discriminant()) % ell
assert disc == 18 and pow(disc,(ell-1)//2,ell)==ell-1
print("scalar relaxation alone: S3 cubic, degree 96 clock field")
