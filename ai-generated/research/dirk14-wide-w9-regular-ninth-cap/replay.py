#!/usr/bin/env python3
"""Exact regular-ninth projected quotient and scalar-source exclusion."""
from hashlib import sha256
from pathlib import Path
import sys

from sympy import CRootOf, Poly, QQ, Rational as Q, cancel, oo, resultant, symbols

R = Path(__file__).resolve().parents[1]
P = R / "dirk14-wide-w9-four-atom"
H = P / "SHA256SUMS"
assert sha256(H.read_bytes()).hexdigest() == "dcb8547bea078a0434ad889ccb6e4ba7ee2005688ab8ed48dda86057ab4e94e6"
for line in H.read_text().splitlines():
    h, f = line.split(maxsplit=1)
    assert sha256((P / f).read_bytes()).hexdigest() == h
sys.path.insert(0, str(P))
from moments import B, Y, S, p, q, j, theta, t, scaled, primitive

H4 = 16200*B**4 - 21023*B**3 + 10230*B**2 - 2211*B + 179
T = (9849600*B**7 - 22185184*B**6 + 21537968*B**5 - 11669562*B**4
     + 3807043*B**3 - 747152*B**2 + 81612*B - 3825)

def monic(f):
    return Poly(f, B, domain=QQ).monic()

def quotient():
    a, b, c = symbols("v2 v1 v0")
    V = a*Y**2 + b*Y + c
    L = (54*B*Y - B - 15*Y)/(9*(16*B-5))
    D = Y*(12*B*Y - B - 3*Y)/(18*(16*B-5))
    d = Y-theta
    M6 = (p*V-j.as_expr())/a
    M7 = d*M6
    C = (d-L)*V+D
    f = -d*p
    jf = Poly(f, Y).integrate().as_expr()
    leading = 10*(3*B-1)/(3*(16*B-5))
    assert cancel(Poly(C, Y).nth(3)-a*leading) == 0
    assert cancel(d-L-leading*(Y-t)) == 0
    assert Poly(f, Y).nth(5) == -1
    assert cancel(f*C-d*jf+a*leading*(Y-t)*M7) == 0
    assert cancel(t-theta-B*(7*B-2)/(15*(3*B-1)*(4*B-1))) == 0
    assert cancel(p.subs(Y,t)-B**3*(8*B-3)*(16*B-5)*(22*B-7)*H4/
                  (50625*(2*B-1)*(3*B-1)**4*(4*B-1)**4)) == 0
    print("Actual wide-W9 shifted C is cubic with guarded leading coefficient; its true first regular contact is (t,p(t)).")

def scalar():
    pole = B**6*(7*B-2)*(8*B-3)*(10*B-3)*(16*B-5)*(24*B-7)*H4
    forms = []
    for k, bdegree in ((5,9),(6,10),(7,11)):
        h, F = scaled(k, 7).clear_denoms(convert=True)
        content = Poly(0, B)
        for x in F.all_coeffs():
            content = content.gcd(Poly(x, B, domain=QQ))
        want = (2*B-1)*(3*B-1)*(4*B-1)**(2 if k<7 else 1)
        assert monic(h) == monic(pole)
        assert content.monic() == monic(want)
        f = primitive(k, 7)
        F = Poly(f, B, S, domain=QQ)
        assert F.degree(B) == bdegree and F.degree(S) == k
        forms.append(f)
    a, b = [Poly(resultant(forms[0], w, S), B, domain=QQ) for w in forms[1:]]
    assert (a.degree(), b.degree()) == (104, 118)
    assert a.gcd(b) == monic(B**30*(2*B-1)**5*(3*B-1)**2*T)
    print("Guarded primitive Jacobi equations: degrees (9,5),(10,6),(11,7); resultant gcd is b^30(2b-1)^5(3b-1)^2 times the stated degree-seven factor.")
    Q7 = Poly(T, B, domain=QQ)
    assert Q7.is_irreducible
    assert Q7.gcd(Q7.diff()).degree() == 0
    assert Q7.count_roots(-oo, oo) == 1
    assert Q7.count_roots(Q(327,1000), Q(328,1000)) == 1
    assert Q7.gcd(Poly(pole*(2*B-1)*(3*B-1)*(4*B-1)*(22*B-7), B, domain=QQ)).degree() == 0
    E = QQ.algebraic_field(CRootOf(T, 0))
    def ev(f):
        a = E.zero
        for v in Poly(f, B, domain=QQ).all_coeffs():
            a = a*E.unit + E.from_sympy(v)
        return a
    pol = []
    for f in forms:
        d = {(k,):ev(v) for (k,), v in Poly(f, S).terms()}
        pol.append(Poly.from_dict(d, S, domain=E))
    assert [z.degree() for z in pol] == [5, 6, 7]
    assert pol[0].gcd(pol[1]).monic() == Poly(S, S, domain=E)
    assert pol[0].gcd(pol[2]).monic() == Poly(S, S, domain=E)
    print("Irreducible degree-seven factor has one simple real embedding in (327/1000,328/1000), away from the specialized poles; each specialized pair gcd is exactly sigma.")

if __name__ == "__main__":
    quotient()
    scalar()
