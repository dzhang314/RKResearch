#!/usr/bin/env python3
"""Exact eight-pool rank-four six-contrast gate with an exterior seed origin."""
from math import gcd, lcm
from functools import reduce

from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx, fmpz, fmpz_poly, nmod_mpoly_ctx

P = 103
X = fmpq_poly([0,1])
C = fmpq_mpoly_ctx.get(('a','r','x'))
a, r, x = C.gens()
b = a*r
zero = C.constant(0)
inv = lambda k: fmpq(1,k)


def jacobi(n):
    f = X**(n+1)*(1-X)**n
    for _ in range(n):
        f = f.derivative()
    q,s = divmod(f,X)
    assert not s and q.degree() == n
    q /= q[n]
    assert all((X*q*X**k).integral()(1) == 0 for k in range(n))
    return q


def ev(f,t):
    return sum((c*t**k for k,c in enumerate(f)),zero)


def exact(f,g):
    h,t = divmod(f,g)
    assert t == 0
    return h


def det(mat):
    if len(mat)==1:
        return mat[0][0]
    return sum((
        (-1)**j*c*det([row[:j]+row[j+1:] for row in mat[1:]])
        for j,c in enumerate(mat[0]) if c != 0
    ),zero)


def cofs(mat):
    return [(-1)**j*det([row[:j]+row[j+1:] for row in mat])
            for j in range(len(mat)+1)]


def residue(value):
    v = fmpq(value)
    d = int(v.denom())
    assert d % P
    return int(v.numer())*pow(d,-1,P)%P


def forms():
    A,B = jacobi(8),jacobi(7)
    assert A.gcd(B).is_one()
    mod = nmod_mpoly_ctx.get(('x',),P)
    xr = mod.gens()[0]
    assert (sum(residue(c)*xr**i for i,c in enumerate(A))).gcd(
        sum(residue(c)*xr**i for i,c in enumerate(B))
    ) == mod.constant(1)
    W = exact(ev(B,a)*ev(A,x)-ev(A,a)*ev(B,x),x-a)
    nu = W.compose(a,r,b)
    mat = [
        [inv(j+2)-a*inv(j+3) for j in range(4)],
        [inv(j+3)-a*inv(j+4) for j in range(4)],
        [r**j*(-inv(j+2)+(1+a)*r*inv(j+3)-a*r*r*inv(j+4))
         for j in range(4)],
    ]
    qhat = [exact(f,(r-1)**2) for f in cofs(mat)]
    assert all(sum((e*f for e,f in zip(row,qhat)),zero) == 0 for row in mat)
    coeff = [a**(3-i)*c for i,c in enumerate(qhat)]
    q = sum((f*x**k for k,f in enumerate(coeff)),zero)

    rzero = W.resultant(q,'x')
    cards = []
    for i in range(8):
        f = fmpq_poly([1])
        for j in range(8):
            if i != j:
                f = f*(X-j)/(i-j)
        cards.append(f[1])
    rlinear = sum((c*W.resultant(q+i,'x') for i,c in enumerate(cards)),zero)
    beta = lambda k: inv((k+2)*(k+3))
    h = [
        sum((
            c*(beta(i+k+2)-(a+b)*beta(i+k+1)+a*b*beta(i+k))
            for k,c in enumerate(coeff)
        ),zero)
        for i in range(9)
    ]
    D = det([[h[i+j] for j in range(5)] for i in range(5)])
    fs = [nu,rzero,rlinear,D]
    assert [f.degrees() for f in fs] == [(14,7,0),(63,21,0),(57,18,0),(40,20,0)]
    return fs


def integer_coefficients(f):
    vals = f.to_dict()
    den = lcm(*(int(x.denom()) for x in vals.values()))
    z = {key:int(c*den) for key,c in vals.items()}
    content = gcd(*z.values())
    assert den%P and content%P
    m,n,k = map(int,f.degrees())
    assert k == 0
    return [fmpz_poly([z.get((i,j,0),0)//content for i in range(m+1)])
            for j in range(n+1)]


def fixed(f,g,m,n):
    i,j = f.degree(),g.degree()
    if i < 0 or j < 0 or (i < m and j < n):
        return fmpz(0)
    result = f.resultant(g)
    if i < m:
        result *= (-1)**(n*(m-i))*g[n]**(m-i)
    if j < n:
        result *= f[m]**(n-j)
    return result


def interpolate(vals):
    fact = fmpz(1)
    coeffs = []
    for k in range(len(vals)):
        q,rem = divmod(vals[0],fact)
        assert rem == 0
        coeffs.append(q)
        vals = [v-u for u,v in zip(vals, vals[1:])]
        fact *= k+1
    r = fmpz_poly()
    for k,v in reversed(list(enumerate(coeffs))):
        r = r*fmpz_poly([-k,1])+v
    return r


def rational_axis(fs):
    gs = [integer_coefficients(f) for f in fs]
    u = fmpz_poly([0,1])
    n,s,_ = map(int,fs[0].degrees())
    degrees, ladders = [],[]
    f0 = lambda t: fmpz_poly([f(t) for f in gs[0]])
    g = fmpz_poly()
    for i in range(1,4):
        m,r,_ = map(int,fs[i].degrees())
        lim = n*r+m*s
        fi = lambda t: fmpz_poly([f(t) for f in gs[i]])
        sample = lambda t: fixed(f0(t),fi(t),s,r)
        proj = interpolate([sample(t) for t in range(lim+1)])
        assert proj(-1)==sample(-1) and proj(lim+1)==sample(lim+1)
        degrees.append(proj.degree())
        g = g.gcd(proj)
        ladders.append(g.degree())
    assert g//gcd(*(int(c) for c in g.coeffs())) == u**84
    assert degrees == [637,567,455] and ladders == [637,91,84]
    print('QQ projection degrees',degrees,'gcd ladder',ladders,'primitive gcd a^84')


def modular_axis(fs):
    ctx = nmod_mpoly_ctx.get(('a','r','x'),P)
    a,r,x = ctx.gens()
    vals = [ctx.from_dict({ij:residue(q) for ij,q in f.to_dict().items()}) for f in fs]
    assert [f.degrees() for f in vals] == [f.degrees() for f in fs]
    proj = [vals[0].resultant(f,'r') for f in vals[1:]]
    assert [f.degrees() for f in proj] == [(637,0,0),(567,0,0),(455,0,0)]
    assert reduce(lambda x,y:x.gcd(y),proj) == a**84
    print('F103 projection degrees [637, 567, 455]; monic gcd a^84')


if __name__ == '__main__':
    fs = forms()
    rational_axis(fs)
    modular_axis(fs)
