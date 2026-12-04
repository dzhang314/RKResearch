"""Exact algebra for the live marked C(2) missing-mask fourth pivot."""
import sys
import warnings
from math import comb

import sympy as s

warnings.filterwarnings("ignore", category=s.utilities.exceptions.SymPyDeprecationWarning)
mode = sys.argv[1]
assert mode in ("fast", "direct")
t, d, q, r = s.symbols("t d q r")

L = sum((-1)**(7-i)*comb(7,i)*comb(7+i,i)*t**i for i in range(8))
D = s.diff(L,t)/56
assert s.Poly(D,t).all_coeffs() == [429,-1287,1485,-825,225,-27,1]
P, rem = s.div(D,t-r,t)
assert s.expand(rem-D.subs(t,r)) == 0
lead = (7-q)*(6-q)*(5-q)
W = lead*t**3-12*(6-q)*(5-q)*t**2+36*(5-q)*t-24
assert s.expand(t*(1-t)*s.diff(W,t,2)+(2-(3-q)*t)*s.diff(W,t)+3*(5-q)*W) == 0
assert s.expand(W.subs(t,1)-(1-q)*(2-q)*(3-q)) == 0

V = s.Poly((t-1)*W,t)
F = s.Poly(t**2*((1-t)*s.diff(W,t)+q*W),t)
G = s.Poly(P.subs(t,d*t),t)
assert V.nth(0) == 24 and F.nth(0) == F.nth(1) == 0
assert s.expand(F.nth(2)-60*(3-q)) == 0
A = G.nth(0)/24
B = (G.nth(1)-A*V.nth(1))/24
R = {j:s.expand(576*(G.nth(j)-A*V.nth(j)-B*V.nth(j-1))) for j in range(2,6)}
E = []
for j in range(3,6):
    e = s.Poly(F.nth(2)*R[j]-F.nth(j)*R[2],d,q,r).primitive()[1]
    assert not e.is_zero
    E.append(e.exquo(s.Poly(q-3,d,q,r)).as_expr())
assert [s.Poly(e,d,q,r).degree_list() for e in E] == [(3,3,5),(4,4,5),(5,5,5)]

# Independently pay nonzero J(xP) at all distinct fixed Lobatto roots.
def mod_coeffs(f,x,p):
    cs = s.Poly(f,x,domain=s.QQ).all_coeffs()
    return s.Poly.from_list([int(s.numer(c))*pow(int(s.denom(c)),-1,p)%p
                             for c in cs],x,modulus=p)
xp = s.Poly(t*P,t).integrate().as_expr()
places = []
for p,want in ((1237,263),(1361,141)):
    assert s.isprime(p) and 429 % p
    dp = s.Poly(D,t,modulus=p)
    assert dp.degree() == 6
    roots = [a for a in range(p) if not dp.eval(a)]
    assert len(roots) == 6
    product = 1
    for a in roots:
        z = mod_coeffs(xp.subs(r,a),t,p)
        for b in roots:
            if a!=b:
                product = product*int(z.eval(b))%p
    assert product == want
    places.append((p,roots))

if mode == "fast":
    Fq = []
    for j,n in [(1,12),(2,15)]:
        res = s.resultant(E[0],E[j],d)
        res = s.rem(res,D.subs(t,r),r)
        assert s.degree(res,q) == n
        fq = s.Poly(res,q,r).exquo(s.Poly((q-3)*(q-5)**3,q,r)).as_expr()
        assert s.degree(fq,q) == n-4
        Fq.append(fq)
    for p,roots in places:
        for a in roots:
            polys = [mod_coeffs(f.subs(r,a),q,p) for f in Fq]
            assert [f.degree() for f in polys] == [8,11]
            assert s.gcd(*polys).degree() == 0
else:
    from sympy.polys.domains import AlgebraicField
    Dp = s.Poly(D,t,domain=s.QQ)
    assert Dp.is_irreducible
    representative = s.CRootOf(D,0)
    K = AlgebraicField(s.QQ,(Dp,representative))
    def field_poly(e):
        terms = {}
        for ij,f in s.Poly(e,d,q).terms():
            cs = [s.QQ.from_sympy(v) for v in s.Poly(f,r).all_coeffs()]
            c = K.dtype(cs,K.mod.to_list(),K.dom)
            if c:
                terms[ij] = c
        return s.Poly.from_dict(terms,d,q,domain=K)
    basis = s.groebner([field_poly(e) for e in E],d,q,domain=K,
                       order="grevlex",method="f5b")
    want = [d**3,d*(q-5),(q-3)*(q-5)]
    assert basis.polys == [s.Poly(z,d,q,domain=K) for z in want]
    assert basis.reduce(d**3)[1].is_zero

print("Exact fixed-root Jacobi obstruction excludes the explicit fourth dirty pivot.")
