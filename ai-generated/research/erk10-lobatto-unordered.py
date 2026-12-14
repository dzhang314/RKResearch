"""The order-ten Lobatto extension: one complete split-place scalar check."""
from itertools import permutations, product
from math import prod
from sympy import Poly, symbols, resultant, expand

X, p, q, w = symbols("X p q w")
ell = 251
P = lambda f, x: Poly(f, x, modulus=ell)
L = 42*X**4 - 84*X**3 + 56*X**2 - 14*X + 1
roots = [15, 94, 158, 237]
assert P(L, X).monic() == P(prod(X-r for r in roots), X)


def I(f):
    return sum(a/(j+1) for (j,),a in Poly(f,X).terms())


def J(f):
    return sum(a*X**(j+1)/(j+1) for (j,),a in Poly(f,X).terms())


U = X**2*(X-p)**2
W = (1-X)**2*(X-q)**2
F = 2520*I(U*W)
G = 2520*I(X*U*W)
H = 12600*I(J(U)*W)
JQ = J(X*(X-p/2)*(X-p)*(X-w))
N = 50400*I(JQ*W)
Z = 10*p**2-15*p*w+6*w**2
assert expand(120*JQ.subs(X,w)+w**3*Z) == 0
assert all(Poly(f,p,q,w).get_domain().is_ZZ for f in (F,G,H,N,Z))
contact = prod(int(resultant(P(Z.subs(w,r),p),P(N.subs({w:r,q:s}),p)))
               for r,s in product(roots,repeat=2)) % ell
assert contact == 176

norm_b = norm_c = 1
for a,b,q0 in permutations(roots,3):
    y,z,u = 1-a,1-b,1-q0
    norm_c = norm_c*(3*u*u-4*u*(y+z)+6*y*z) % ell
for a, q0 in permutations(roots,2):
    norm_b = norm_b*(2*(1-a)-(1-q0)) % ell
assert (norm_b, norm_c) == (232,105)

D0 = P(X*L,X).monic()


def I_mod(f):
    return sum(int(a)*pow(j+1,-1,ell) for (j,),a in f.terms())%ell


Ms = {a:I_mod(P(1-X,X)*D0.exquo(P(X-a,X))) for a in roots}
assert tuple(Ms.values()) == (162,184,67,89)
linear_independence = final = 1
disc = []
for q0 in roots:
    hp = P(H.subs(q,q0),p)
    assert hp.degree()==2
    disc.append(int(hp.discriminant())%ell)
    assert pow(disc[-1],(ell-1)//2,ell)==ell-1
    fp = P(F.subs(q,q0),p)%hp
    gp = P(G.subs(q,q0),p)%hp
    linear_independence *= int(hp.LC()*(fp.nth(0)*gp.nth(1)-fp.nth(1)*gp.nth(0)))
    linear_independence %= ell
    for a,b in permutations([r for r in roots if r != q0],2):
        term = lambda r: Ms[r]*r*(1+q0-2*r)*P((r-p)**2,p)*(r*fp-gp)
        final = final*int(resultant(hp,(term(a)-term(b))%hp)) % ell
assert disc == [170,46,95,184]
assert (linear_independence,final)==(13,232)
print("four simple Lobatto residues and nonsquare mixed discriminants")
print("contact 176; rear ghost gates 232,105; seam ratio 13; final 232 mod 251")
