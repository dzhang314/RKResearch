#!/usr/bin/env python3
"""Exact proper-clean primitive gates for the deficient nonplateau rank."""
from itertools import combinations
import sys

import flint
import sympy as s


mode = sys.argv[1] if len(sys.argv) > 1 else "standard"
assert mode in {"standard", "direct"}
direct = mode == "direct"
x, y, r, a, t, u = s.symbols("x y r a t u")
L6 = s.legendre(6, 2*x-1).expand()
L7 = s.legendre(7, 2*x-1).expand()
H = s.div(L6+L7, x, x)[0].expand()
assert s.expand(x*H-L6-L7) == 0


def deflate(expr, root, var):
    """Synthetic division by a monic linear factor; discard only remainder."""
    coeffs = s.Poly(expr, var).all_coeffs()
    work = coeffs[:1]
    for c in coeffs[1:-1]:
        work.append(s.expand(c+root*work[-1]))
    return s.expand(sum(c*var**(len(work)-1-i) for i, c in enumerate(work)))


def intpoly(p, lo, hi, y):
    return s.expand(sum(c*(hi**(k[0]+1)-lo**(k[0]+1))/s.Integer(k[0]+1)
                        for k, c in s.Poly(p, y).terms()))


def zz_mpoly(expr, variables, context):
    p = s.Poly(expr, *variables, domain=s.QQ).clear_denoms()[1]
    return context.from_dict({k: int(v) for k, v in p.terms()})


def flint_univar(poly):
    coeff = poly.to_dict()
    return flint.fmpz_poly([int(coeff.get((j,)+(0,)*(len(poly.degrees())-1), 0))
                            for j in range(poly.degrees()[0]+1)])


def zz_univar(expr, var):
    return flint.fmpz_poly(list(map(int, reversed(s.Poly(expr, var, domain=s.QQ)
                                                  .clear_denoms()[1].all_coeffs()))))


def primitive(p):
    _, factors = p.factor()
    q = flint.fmpz_poly([1])
    for f, k in factors:
        q *= f**k
    return q if q.leading_coefficient() > 0 else -q


def fixed_norm(poly, prime, nroots, expected):
    coeffs = list(map(int, reversed(s.Poly(poly, x).all_coeffs())))
    c = flint.nmod_poly(coeffs, prime)
    assert c.degree() == nroots
    if direct:
        roots = [z for z in range(prime) if c(z) == 0]
    else:
        _, factors = c.factor()
        assert len(factors) == nroots
        assert all(f.degree() == k == 1 for f, k in factors)
        roots = sorted(int(-f[0]/f[1]) for f, _ in factors)
    assert len(roots) == nroots and all(c(z) == 0 for z in roots)
    count = 0
    prod = 1
    for v in roots:
        for j, k in combinations([z for z in roots if z != v], 2):
            if direct:
                # Use the complementary monic factors rather than division.
                data = [coeffs[-1] % prime]
                for z in roots:
                    if z in (j, k):
                        continue
                    other = [0]*(len(data)+1)
                    for i, d in enumerate(data):
                        other[i] = (other[i]-z*d) % prime
                        other[i+1] = (other[i+1]+d) % prime
                    data = other
            else:
                q, rem = divmod(c, flint.nmod_poly([-j, 1], prime) *
                                  flint.nmod_poly([-k, 1], prime))
                assert not rem
                data = list(map(int, q.coeffs()))
            val = sum(int(d)*pow(v, i+2, prime)*pow(i+2, -1, prime)
                      for i, d in enumerate(data)) % prime
            prod = prod*val % prime
            count += 1
    assert prod == expected
    print(f"fixed norm: {count} roles mod {prime}, product {prod}")


fixed_norm(L7, 643, 7, 67)
fixed_norm(L7, 673, 7, 146)
fixed_norm(H, 40849, 6, 40797)

num = L7.subs(x, r)*H - H.subs(x, r)*L7
Q = deflate(num, r, x) if direct else s.cancel(num/(x-r)).expand()
assert s.expand((x-r)*Q-num) == 0
assert s.degree(Q, x) == 6
P = Q.subs(x, r*y).expand()
J2 = y*y-y+s.Rational(1, 5)
J3 = y**3-s.Rational(3, 2)*y*y+s.Rational(9, 14)*y-s.Rational(1, 14)
for j, J in ((2, J2), (3, J3)):
    assert all(intpoly(J*y*(1-y)*y**k, 0, 1, y) == 0 for k in range(j))
N = J3+u*J2
if direct:
    keep = [s.Poly(P, y).nth(j) for j in range(7)]
    for j in range(6, 2, -1):
        for k in range(3):
            keep[j-3+k] = s.expand(keep[j-3+k]-keep[j]*s.Poly(N, y).nth(k))
    rem = keep[:3]
else:
    pol = s.Poly(s.rem(P, N, y), y)
    rem = [pol.nth(j) for j in range(3)]
context = flint.fmpz_mpoly_ctx.get(("r", "u"))
comp = [zz_mpoly(x, (r, u), context) for x in rem]
pairs = ((0, 1), (1, 2), (0, 2))
if direct:
    rr = [flint_univar(comp[i].resultant(comp[j], 1)) for i, j in pairs]
else:
    rr = [zz_univar(s.resultant(rem[i], rem[j], u), r) for i, j in pairs]
assert [p.degree() for p in rr] == [96, 96, 96]
hr = primitive(zz_univar(H.subs(x, r), r))
assert primitive(rr[0].gcd(rr[1]).gcd(rr[2])) == flint.fmpz_poly([0, 1])**24 * hr**4
print("three-later cubic gate: resultant degrees 96,96,96; primitive gcd r^24 H^4")

# For the final origin-clean case, t is a root of Q_r, and a is a
# different root. The divided difference is monic up to Q_r's leader.
qa, qt = Q.subs(x, a), Q.subs(x, t)
dif = deflate(qa-qt, t, a) if direct else s.cancel((qa-qt)/(a-t)).expand()
assert s.expand((a-t)*dif-qa+qt) == 0
if direct:
    Qa = deflate(Q, a, x)
    Qat = deflate(Qa, t, x)
else:
    Qa = s.div(Q, x-a, x)[0]
    Qat = s.div(Q, (x-a)*(x-t), x)[0]
forward = intpoly(x*(x-r)*Qat, 0, r, x)
reverse = intpoly(Qa, t, 1, x)
context = flint.fmpz_mpoly_ctx.get(("r", "a", "t"))
dif, qt, forward, reverse = [zz_mpoly(p, (r, a, t), context)
                            for p in (dif, qt, forward, reverse)]
norms = []
for p in (forward, reverse):
    if direct:
        inner = p.resultant(dif, 1)
        outer = inner.resultant(qt, 2)
    else:
        inner = dif.resultant(p, 1)
        outer = qt.resultant(inner, 2)
    assert all(i[1:] == (0, 0) for i in outer.to_dict())
    norms.append(flint_univar(outer))
assert [p.degree() for p in norms] == [654, 540]
guard = hr**40
if direct:
    co = []
    for p in norms:
        q, res = divmod(p, guard)
        assert not res
        co.append(primitive(q))
    # Prove over Q that there is no additional common factor, using a prime
    # with full degree on both exact integral cofactors. No tableau
    # parameter is being reduced to a finite field.
    ok = False
    for prime in (1009, 1013, 202751):
        pp = [flint.nmod_poly([int(c) % prime for c in q.coeffs()], prime) for q in co]
        if all(p.degree() == q.degree() for p, q in zip(pp, co)):
            if pp[0].gcd(pp[1]).degree() == 0:
                ok = True
                break
    assert ok
else:
    assert primitive(norms[0].gcd(norms[1])) == guard
print("last origin-clean gate: norm degrees 654,540; primitive gcd H^40")
