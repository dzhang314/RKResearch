#!/usr/bin/env python3
"""Exact scalar gates for the six-distinct-clock ERK10 seven-zero exit."""
import sympy as S

X, p, q = S.symbols("X p q")
L4 = 42*X**4 - 84*X**3 + 56*X**2 - 14*X + 1


def I(f):
    return S.expand(sum(c/(i+1) for (i,), c in S.Poly(f, X).terms()))


def J(f):
    return S.expand(sum(c*X**(i+1)/(i+1) for (i,), c in S.Poly(f, X).terms()))


def prim(f, *indets):
    return S.Poly(f, *indets, domain=S.QQ).clear_denoms(convert=True)[1].primitive()[1].as_expr()


U = X**2*(X-p)**2
W = (1-X)**2*(X-q)**2
F, G = I(U*W), I(X*U*W)
H = prim(I(J(U)*W), p, q)
assert S.expand(12600*I(J(U)*W)) == H
assert all(I((1-X)*X**(j+1)*L4)==0 for j in range(4))
assert S.resultant(L4, H.subs(p, 1).subs(q, X), X) == 54289
assert S.resultant(L4, 12*X**2-30*X+20, X) == 5171616

# Old8 live: the already checked projection recovers p=12,q=21
# at the good place of its degree-57 field.
assert H.subs({p:12, q:21}) % 41 == 13

# Old8 ghost: exact tests imply H=0 and G=gF. F cannot vanish.
r_fg = S.resultant(prim(F,p,q), prim(G,p,q), q)
r_fh = S.resultant(prim(F,p,q), H, q)
assert S.gcd(S.Poly(r_fg,p,domain=S.QQ),S.Poly(r_fh,p,domain=S.QQ)).degree() == 0

vv = [I(X**j*(1-X)*(X-q)*J(U)) for j in (0,1)]
ww = [I(X**j*(1-X)*(X-q)*U*(X*F-G)) for j in (0,1)]
P = prim(vv[0]*ww[1]-vv[1]*ww[0],p,q)
resultant = S.resultant(H,P,p)
factors = S.factor_list(resultant,q)[1]
assert [(S.degree(f,q), m) for f,m in factors] == [(2,1),(2,2),(12,1)]
assert [f for f,m in factors[:2]] == [14*q**2-16*q+5,15*q**2-20*q+7]
for f,expect in zip([x for x,_ in factors[:2]], [0,1]):
    A = S.QQ.algebraic_field(S.CRootOf(f,q,0))
    assert A.mod.degree() == 2

    def specialize(poly):
        return S.Poly.from_dict({
            i: A([S.QQ.convert(c) for c in S.Poly(S.rem(a,f,q),q).all_coeffs()])
            for i,a in S.Poly(poly,p).terms()
        },p,domain=A)

    gg = specialize(H).gcd(specialize(P))
    assert gg.as_expr() == (p if expect else 1)

Q = S.Poly(factors[-1][0],q,domain=S.QQ)
Q29 = Q.set_modulus(29)
assert Q29.degree() == 12 and Q29.is_irreducible
hlin = S.Poly(S.subresultants(H,P,p)[-2],p)
assert hlin.degree() == 1
d, n = (S.Poly(hlin.nth(j),q,domain=S.QQ) for j in (1,0))
assert S.gcd(d,Q).degree() == 0
prime, q0 = 13, 2


def mod(c):
    a,b = map(int,S.Rational(c).as_numer_denom())
    return a*pow(b,-1,prime) % prime


assert mod(Q.LC()) != 0 and mod(Q.eval(q0)) == 0 and mod(Q.diff().eval(q0)) != 0
assert mod(d.eval(q0)) != 0
p0 = -mod(n.eval(q0))*pow(mod(d.eval(q0)),-1,prime) % prime
assert p0 == 10 and mod(H.subs({p:p0,q:q0})) == 0
assert mod(P.subs({p:p0,q:q0})) == 0


def value(poly):
    return mod(poly.subs({p:p0,q:q0}))


f,g = map(value,(F,G))
assert f == 9 and g == 3
g0 = g*pow(f,-1,prime)%prime
assert g0 == 9

B = [value(I(X**j*X*(1-X)*(X-p)*(X-q))) for j in range(6)]
assert B == [0,5,7,11,10,6]
gram = S.Matrix(3,3,lambda i,j:B[i+j])
rhs = S.Matrix([-B[i+3] for i in range(3)])
invdet = pow(int(gram.det()),-1,prime)
assert int(gram.det()) % prime == 8
c = [int(a)*invdet % prime for a in gram.adjugate()*rhs]
cubic = S.Poly(X**3+c[2]*X**2+c[1]*X+c[0],X,modulus=prime)
assert cubic.as_expr() == X**3-4*X**2+6*X+1
assert all(cubic.eval(k) % prime != 0 for k in range(prime))
L13 = S.Poly(L4,X,modulus=prime)
theta = S.Poly((1+q0-2*X)*X*(X-p0)*(X-g0),X,modulus=prime)
theta = theta*S.invert(L13,cubic) % cubic
assert theta.as_expr() == -4*X**2+6*X+5

print("Lobatto singular resultants 54289 and 5171616; delayed-live seam residue 13 at 41")
print("old8 ghost: two exceptional quadratic fibers and one irreducible degree-12 field")
print("mod 13: (p,q,g)=(10,2,9); cubic x^3-4*x^2+6*x+1; rear remainder -4*x^2+6*x+5")
