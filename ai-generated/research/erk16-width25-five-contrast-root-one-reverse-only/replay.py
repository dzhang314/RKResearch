#!/usr/bin/env python3
"""Exact two-axis projection and geometric characteristic-103 cubic gate."""
from functools import reduce
from itertools import combinations, product
from math import gcd, lcm
import sys

from flint import (
    fmpq, fmpq_mpoly_ctx, fmpz, fmpz_poly,
    fq_default_ctx, fq_default_poly_ctx, nmod_mpoly_ctx, nmod_poly,
)

PRIME = 103
A6 = [1050, -4200, 6935, -6000, 2828, -672, 60]
R6 = [1440, -11712, 39376, -70520, 71425, -39000, 9000]
SHAPE = (32, 16)
BOUND = 2 * SHAPE[0] * SHAPE[1]


def det(mat, zero):
    if len(mat) == 1:
        return mat[0][0]
    return sum((
        (-1)**j * c * det([row[:j] + row[j+1:] for row in mat[1:]], zero)
        for j, c in enumerate(mat[0]) if c != 0
    ), zero)


def local(a, r, inv):
    return [
        [inv(j+2) - a*inv(j+3) for j in range(4)],
        [inv(j+3) - a*inv(j+4) for j in range(4)],
        [r**j*(-inv(j+2) + (1+a)*r*inv(j+3) - a*r*r*inv(j+4))
         for j in range(4)],
    ]


def moment_minors(a, r, qhat, inv, zero, first=None):
    q = [a**(3-k)*c for k, c in enumerate(qhat)]
    b = a*r
    beta = lambda k: inv((k+2)*(k+3))
    moments = [
        sum((
            c*(beta(i+k+2) - (a+b)*beta(i+k+1) + a*b*beta(i+k))
            for k, c in enumerate(q)
        ), zero)
        for i in range(9)
    ]
    mat = [[moments[i+j] for j in range(4)] for i in range(6)]
    rows = list(combinations(range(6), 4))
    return [det([mat[i] for i in ids], zero) for ids in rows[:first]]


def symbolic(ctx, inv):
    a, r = ctx.gens()
    zero = ctx.constant(0)
    mat = local(a, r, inv)
    q = []
    for j in range(4):
        d = (-1)**j * det([row[:j] + row[j+1:] for row in mat], zero)
        qj, rem = divmod(d, (r-1)**2)
        assert rem == 0
        q.append(qj)
    for row in mat:
        assert sum((c*v for c, v in zip(row, q)), zero) == 0
    out = moment_minors(a, r, q, inv, zero, first=4)
    assert all(x.degrees() == SHAPE for x in out)
    return out


def axis_factor(pol, k):
    x = pol([0, 1])
    if k == 0:
        return x**160 * (x-1)**32 * pol(A6)**16
    return x**144 * (x-1)**32 * (pol(R6)*(4*x-3)*(6*x-5))**16


def primitive_integer(coeffs):
    common = gcd(*(int(v) for v in coeffs))
    assert common
    return common


def interpolate(vals):
    fac = fmpz(1)
    cs = []
    for k in range(len(vals)):
        v, rem = divmod(vals[0], fac)
        assert rem == 0
        cs.append(v)
        vals = [b-a for a, b in zip(vals, vals[1:])]
        fac *= k+1
    pol = fmpz_poly()
    for k, v in reversed(list(enumerate(cs))):
        pol = pol*fmpz_poly([-k, 1])+v
    return pol


def fixed(f, g, degree):
    m, n = f.degree(), g.degree()
    if m < 0 or n < 0 or (m < degree and n < degree):
        return fmpz(0)
    value = f.resultant(g)
    if m < degree:
        assert degree % 2 == 0 and n == degree
        return g[degree]**(degree-m)*value
    if n < degree:
        assert m == degree
        return f[degree]**(degree-n)*value
    return value


def exact_axes():
    forms = symbolic(fmpq_mpoly_ctx.get(('a', 'r')), lambda k: fmpq(1, k))
    integer = []
    for form in forms:
        d = form.to_dict()
        den = lcm(*(int(v.denom()) for v in d.values()))
        ints = {ij: int(v*den) for ij, v in d.items()}
        unit = primitive_integer(ints.values())
        assert den % PRIME and unit % PRIME
        integer.append({ij: v//unit for ij, v in ints.items()})
    for k, name in enumerate(('a', 'r')):
        degree = SHAPE[1-k]
        coeff = [
            [fmpz_poly([
                f.get((i, j) if k == 0 else (j, i), 0)
                for i in range(SHAPE[k]+1)
            ]) for j in range(degree+1)]
            for f in integer
        ]
        ev = lambda j, t: fmpz_poly([p(t) for p in coeff[j]])
        fixed_first = [ev(0, t) for t in range(BOUND+1)]
        degrees, gcds = [], []
        g = fmpz_poly()
        for j in range(1, 4):
            rs = interpolate([
                fixed(f, ev(j, t), degree) for t, f in enumerate(fixed_first)
            ])
            for t in (-1, BOUND+1):
                assert rs(t) == fixed(ev(0, t), ev(j, t), degree)
            degrees.append(rs.degree())
            g = g.gcd(rs)
            gcds.append(g.degree())
        signs = -1 if g.leading_coefficient() < 0 else 1
        g = g // (signs * primitive_integer(g.coeffs()))
        assert g == axis_factor(fmpz_poly, k)
        assert degrees == [(864, 880)[k]]*3
        assert tuple(gcds) == ((864, 504, 288), (880, 520, 304))[k]
        print('exact axis', name, 'resultants', degrees, 'gcd ladder', gcds, flush=True)


def modular_axes():
    inv = lambda k: pow(k, -1, PRIME)
    forms = symbolic(nmod_mpoly_ctx.get(('a', 'r'), PRIME), inv)
    pol = lambda coeff: nmod_poly(coeff, PRIME)
    mono = lambda f: f * inv(int(f[f.degree()]))
    for k, other in enumerate(('r', 'a')):
        projected = [forms[0].resultant(m, other) for m in forms[1:]]
        g = reduce(lambda a, b: a.gcd(b), projected)
        coeff = [0]*(g.degrees()[k]+1)
        for ij, v in g.to_dict().items():
            assert ij[1-k] == 0
            coeff[ij[k]] = int(v)
        assert mono(pol(coeff)) == mono(axis_factor(pol, k))
        print('modular axis', ('a', 'r')[k], 'gcd degree', len(coeff)-1, flush=True)


def kernel(mat, F):
    mat = [row[:] for row in mat]
    pivots = []
    for k in range(4):
        found = next((j for j in range(len(pivots), 3) if mat[j][k] != 0), None)
        if found is None:
            continue
        i = len(pivots)
        mat[i], mat[found] = mat[found], mat[i]
        pivot = mat[i][k]
        mat[i] = [v/pivot for v in mat[i]]
        for j in range(3):
            if j != i:
                c = mat[j][k]
                mat[j] = [y-c*x for y, x in zip(mat[j], mat[i])]
        pivots.append(k)
        if len(pivots) == 3:
            break
    out = []
    for k in range(4):
        if k not in pivots:
            v = [F(0)]*4
            v[k] = F(1)
            for j, pivot in enumerate(pivots):
                v[pivot] = -mat[j][k]
            out.append(v)
    return out


def geometric():
    F = fq_default_ctx(PRIME, 4, 'z')
    P = fq_default_poly_ctx(F)
    A = P(A6)
    R = P(R6)*P([-3, 4])*P([-5, 6])
    assert A.degree() == 6 and R.degree() == 8 and A(0)*A(1)*R(0)*R(1) != 0
    aa = [a for a, m in A.roots() if m == 1]
    rr = [r for r, m in R.roots() if m == 1]
    assert (len(aa), len(rr)) == (6, 8)
    inv = lambda n: F(pow(n, -1, PRIME))
    counts = [0, 0]
    for a, r in product(aa, rr):
        assert a != 0 and a != 1 and r != 0 and r != 1 and a*r != 1
        M = local(a, r, inv)
        basis = kernel(M, F)
        assert len(basis) in (1, 2)
        assert all(
            sum((x*y for x, y in zip(row, v)), F(0)) == 0
            for row in M for v in basis
        )
        counts[len(basis)-1] += 1
        assert any(c != 0 for c in moment_minors(a, r, basis[-1], inv, F(0)))
        if len(basis) == 2:
            q = [P([m, n]) for m, n in zip(*basis)]
            mins = moment_minors(a, r, q, inv, P(0))
            assert all(f.degree() <= 4 for f in mins)
            assert reduce(lambda x, y: x.gcd(y), mins).monic().is_one()
    assert counts == [42, 6]
    print('F_103^4 ordered pairs 48; local kernel dimensions 1/2: 42/6; all full Hankel rank')


if __name__ == '__main__':
    if sys.argv[1:] != ['--mod-only']:
        assert not sys.argv[1:]
        exact_axes()
    modular_axes()
    geometric()
