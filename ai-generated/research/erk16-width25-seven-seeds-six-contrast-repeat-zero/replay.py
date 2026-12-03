#!/usr/bin/env python3
"""Exact two-inner endpoint projection for six contrasts ending at clock zero."""
from functools import reduce
from itertools import combinations

from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx


def check(prime):
    ctx = (nmod_mpoly_ctx.get(('u', 'x'), prime)
           if prime else fmpq_mpoly_ctx.get(('u', 'x')))
    u, x = ctx.gens()
    zero = ctx.constant(0)
    inv = (lambda n: pow(n, -1, prime)) if prime else (lambda n: fmpq(1, n))

    def det(mat):
        if len(mat) == 1:
            return mat[0][0]
        return sum((
            (-1)**j*c*det([row[:j]+row[j+1:] for row in mat[1:]])
            for j,c in enumerate(mat[0]) if c != 0
        ), zero)

    def cofs(mat):
        return [(-1)**j*det([row[:j]+row[j+1:] for row in mat])
                for j in range(len(mat)+1)]

    def common(forms):
        return reduce(lambda a, b: a.gcd(b), forms)

    def exact(f, g):
        q, rem = divmod(f, g)
        assert rem == 0
        return q

    outer = [
        [u**k*inv(k+2) for k in range(5)],
        [u**k*inv(k+3) for k in range(5)],
        [ctx.constant(inv((k+1)*(k+2))) for k in range(5)],
        [ctx.constant(2*inv((k+1)*(k+2)*(k+3))) for k in range(5)],
    ]
    raw = cofs(outer)
    factor = u*(u-1)**2
    assert common(raw) == factor
    q = [exact(s, factor) for s in raw]
    assert all(sum((a*b for a,b in zip(row,q)), zero) == 0 for row in outer)
    beta = lambda k: inv((k+2)*(k+3))
    mom = [
        sum((v*(beta(i+k+1)-u*beta(i+k)) for k,v in enumerate(q)), zero)
        for i in range(9)
    ]
    H = [[mom[i+j] for j in range(5)] for i in range(5)]
    Delta = det(H)
    assert Delta.degrees() == (25, 0)

    left = sum((
        v*(x**(k+3)*inv(k+3)-u*x**(k+2)*inv(k+2))
        for k,v in enumerate(q)
    ), zero)
    right = sum((
        v*((1-x**(k+2))*inv(k+2)-(1-x**(k+3))*inv(k+3))
        for k,v in enumerate(q)
    ), zero)
    left = exact(left, x**2*(x-u)**2)
    right = exact(right, x**2*(x-1)**2)
    assert left.degrees() == (3, 3) and right.degrees() == (4, 3)

    tests = [Delta]
    for rows in combinations(range(5), 4):
        z = sum((v*x**k for k,v in enumerate(cofs([H[i] for i in rows]))), zero)
        assert z.degrees()[1] == 4
        tests.extend([z.resultant(left,'x'), z.resultant(right,'x')])
    assert len(tests) == 11 and common(tests) == ctx.constant(1)
    print('field', prime or 'QQ', 'outer gcd u(u-1)^2; determinant degree 25;',
          'five cofactor pairs; two-inner gcd 1')


if __name__ == '__main__':
    check(0)
    check(103)
