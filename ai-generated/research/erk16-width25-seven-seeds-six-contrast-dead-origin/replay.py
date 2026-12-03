#!/usr/bin/env python3
"""Eight live pools give a small Jacobi gate for the dead-origin six-label case."""
from itertools import combinations
from math import comb

from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx, nmod_mpoly_ctx, nmod_poly

PRIME = 103


def jacobi(n):
    X = fmpq_poly([0, 1])
    f = X**n*(1-X)**(n+1)
    for _ in range(n):
        f = f.derivative()
    q, r = divmod(f, 1-X)
    assert r == 0 and q.degree() == n
    q /= q[n]
    assert all(((1-X)*q*X**k).integral()(1) == 0 for k in range(n))
    return q


A, B = jacobi(8), jacobi(7)
assert A.gcd(B).is_one()


def residue(x):
    x = fmpq(x)
    den = int(x.denom())
    assert den % PRIME
    return (int(x.numer())*pow(den, -1, PRIME)) % PRIME


def forms(ctx, inv, scalar):
    u, v, x = ctx.gens()
    z = 1-v
    zero = ctx.constant(0)

    def exact(f, g):
        h, r = divmod(f, g)
        assert r == 0
        return h

    def at(q, t):
        return sum((scalar(q[j])*t**j for j in range(q.degree()+1)), zero)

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

    nu = exact(at(B,u)*at(A,z)-at(A,u)*at(B,z), z-u)
    outer = [[u**k*inv(k+n+1) for k in range(5)] for n in (1,2)] + [
        [sum((
            (-1)**j*comb(k,j)*v**j*inv(j+n+1) for j in range(k+1)
        ), zero) for k in range(5)]
        for n in (1,2)
    ]
    q = [exact(c,u*v) for c in cofs(outer)]
    assert all(sum((a*b for a,b in zip(row,q)),zero) == 0 for row in outer)
    alpha = lambda k: inv((k+1)*(k+2))
    moments = [
        sum((
            c*(alpha(i+k+2)-(u+z)*alpha(i+k+1)+u*z*alpha(i+k))
            for k,c in enumerate(q)
        ), zero)
        for i in range(9)
    ]
    H = [[moments[i+j] for j in range(5)] for i in range(5)]
    delta = det(H)
    Z4 = sum((c*x**j for j,c in enumerate(cofs(H[:4]))), zero)
    left = exact(sum((
        c*(x**(k+3)*inv(k+3)-u*x**(k+2)*inv(k+2))
        for k,c in enumerate(q)
    ), zero), x**2*(x-u)**2)
    return [nu, delta, Z4, left]


def run():
    rational = forms(fmpq_mpoly_ctx.get(('u','v','x')), lambda n:fmpq(1,n), fmpq)
    ctx = nmod_mpoly_ctx.get(('u','v','x'), PRIME)
    modular = forms(ctx, lambda n:pow(n,-1,PRIME), residue)
    shape = [(7,7,0), (35,35,0), (28,28,4), (5,6,3)]
    assert [f.degrees() for f in rational] == shape
    assert [f.degrees() for f in modular] == shape
    for r,m in zip(rational,modular):
        assert ctx.from_dict({ij:residue(val) for ij,val in r.to_dict().items()}) == m
    nu, delta, z4, left = modular
    g = z4.resultant(left, 'x')
    assert g.degrees() == (104,108,0)
    dproj = nu.resultant(delta, 'v')
    gproj = nu.resultant(g, 'v')
    assert dproj.degrees() == (490,0,0)
    assert gproj.degrees() == (1484,0,0)
    assert dproj.gcd(gproj) == ctx.constant(1)
    print('rational-to-103 input shapes match; Hankel determinant bidegree 35/35')
    print('Jacobi gate 7/7; inner resultant 104/108; projected degrees 490/1484; gcd 1')


if __name__ == '__main__':
    run()
