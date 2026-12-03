"""Exact local suffix identities. A polynomial is a map from monomials to coefficients."""
from fractions import Fraction

def add(*polynomials):
    coeff = {}
    for p in polynomials:
        for mon, k in p.items():
            coeff[mon] = coeff.get(mon, 0) + k
    return {m:k for m,k in coeff.items() if k}

def neg(p):
    return {m:-k for m,k in p.items()}

def mul(p,q):
    d = {}
    for m,c in p.items():
        for n,e in q.items():
            mn = tuple(sorted(m+n))
            d[mn] = d.get(mn, 0) + c*e
    return {m:k for m,k in d.items() if k}

hp,hq,hg,bp,bq = ({(x,):1} for x in ('hp','hq','hg','bp','bq'))
# Coordinates p, q and g in (6), in precisely that order; beta_g=0.
v = [mul(hg,bq),neg(mul(hg,bp)),add(mul(hq,bp),neg(mul(hp,bq)))]
assert not add(*(mul(x,z) for x,z in zip([hp,hq,hg],v)))
assert not add(*(mul(x,z) for x,z in zip([bp,bq,{}],v)))
assert mul(bp,v[0]) == {('bp','bq','hg'):1}
print('Exact two-row cancellation and nonzero pointwise ordinary weight.')

# The first three scalar quadrature moments cannot come from one clock.
m0,m1,m2 = map(Fraction,['1','1/2','1/3'])
assert m0*m2-m1*m1 == Fraction(1,12)
print('Exact one-clock scalar Hankel obstruction: 1/12.')
