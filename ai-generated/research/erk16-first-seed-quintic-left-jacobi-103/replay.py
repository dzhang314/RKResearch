#!/usr/bin/env python3
"""Direct degree-210 quintic deflated norms in characteristic 103."""
from itertools import combinations

from flint import fq_default_ctx, fq_default_poly_ctx, nmod_mat, nmod_poly

p = 103
pairs = list(combinations(range(7), 2))
n = len(pairs)
zero, one = (0, 0), (1, 0)


def jacobi(k):
    x = nmod_poly([0, 1], p)
    f = x ** (k+1) * (1-x) ** k
    for _ in range(k):
        f = f.derivative()
    f, rem = divmod(f, x)
    assert rem == 0 and f.degree() == k
    f *= pow(int(f[k]), -1, p)
    for j in range(k):
        g = x ** (j+1) * f
        assert sum(int(g[i]) * pow(i+1, -1, p)
                   for i in range(g.degree()+1)) % p == 0
    return f


A, B = jacobi(7), jacobi(8)


def quartic_drop():
    field = fq_default_ctx(p, 12, "z")
    polys = fq_default_poly_ctx(field)
    x = polys.gen()
    a = polys(list(map(int, A)))
    roots = [r for r, multiplicity in a.roots() if multiplicity == 1]
    assert len(roots) == 7 and all(r != 0 for r in roots)
    count = 0
    for u in roots:
        for r, s in combinations([v for v in roots if v != u], 2):
            q, rem = divmod(a, (x-u)*(x-r)*(x-s))
            assert rem == 0
            first = sum((q[j]*u**(j+2)*field(pow(j+2, -1, p))
                         for j in range(q.degree()+1)), field(0))
            assert first != 0
            count += 1
    assert count == 105
    print("Jacobi7: 105 nonzero marked first primitives in degree 12")


def add(x, y):
    return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)


def sub(x, y):
    return ((x[0]-y[0]) % p, (x[1]-y[1]) % p)


def mul(x, y):
    return ((x[0]*y[0]-x[1]*y[1]) % p,
            (x[0]*y[1]+x[1]*y[0]) % p)


def inv(x):
    scale = pow((x[0]*x[0]+x[1]*x[1]) % p, -1, p)
    return (x[0]*scale % p, -x[1]*scale % p)


def power(x, k):
    if k < 0:
        x, k = inv(x), -k
    y = one
    for _ in range(k):
        y = mul(y, x)
    return y


def eval2(coeffs, x):
    y = zero
    for c in reversed(coeffs):
        y = add(mul(y, x), c)
    return y


def ma(x, y):
    return x[0]+y[0], x[1]+y[1]


def ms(x, y):
    return x[0]-y[0], x[1]-y[1]


def mm(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def scale(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def matrix(entries):
    return (nmod_mat(n, n, [v[0] for v in entries], p),
            nmod_mat(n, n, [v[1] for v in entries], p))


def determinant(m):
    u, v = [[list(map(int, row)) for row in piece.tolist()] for piece in m]
    det = one
    for j in range(n):
        k = next((k for k in range(j, n)
                  if u[k][j] != 0 or v[k][j] != 0), n)
        if k == n:
            return zero
        if k != j:
            u[k], u[j] = u[j], u[k]
            v[k], v[j] = v[j], v[k]
            det = sub(zero, det)
        q = (u[j][j], v[j][j])
        det = mul(det, q)
        qi = inv(q)
        for i in range(j+1, n):
            if u[i][j] == 0 and v[i][j] == 0:
                continue
            a, b = mul((u[i][j], v[i][j]), qi)
            for l in range(j+1, n):
                u[i][l] = (u[i][l]-a*u[j][l]+b*v[j][l]) % p
                v[i][l] = (v[i][l]-a*v[j][l]-b*u[j][l]) % p
    return det


def quintic():
    assert pow(-1, (p-1)//2, p) == p-1
    aa = [(int(A[j]), 0) for j in range(9)]
    bb = [(int(B[j]), 0) for j in range(9)]
    zmat = nmod_mat(n, n, p)
    identity = nmod_mat(n, n, [int(i == j) for i in range(n)
                                          for j in range(n)], p)

    def values(u):
        au, bu = eval2(aa, u), eval2(bb, u)
        assert au != zero
        f = [sub(mul(au, t), mul(bu, s)) for s, t in zip(aa, bb)]
        w = [zero]*9
        for j in range(7, -1, -1):
            w[j] = add(f[j+1], mul(u, w[j+1]))
        assert add(f[0], mul(u, w[0])) == zero and w[7] == au
        ai = inv(au)
        c = [[zero]*7 for _ in range(7)]
        for j in range(6):
            c[j+1][j] = one
        for j in range(7):
            c[j][6] = sub(zero, mul(w[j], ai))
        plus = matrix([
            sub(add(c[i][k] if j == l else zero,
                    c[j][l] if i == k else zero),
                add(c[j][k] if i == l else zero,
                    c[i][l] if j == k else zero))
            for i, j in pairs for k, l in pairs
        ])
        prod = matrix([
            sub(mul(c[i][k], c[j][l]), mul(c[i][l], c[j][k]))
            for i, j in pairs for k, l in pairs
        ])
        q = [(zmat, zmat)]*8
        for j in range(7, 1, -1):
            q[j-2] = ms(ma((identity*w[j][0], identity*w[j][1]),
                           mm(plus, q[j-1])), mm(prod, q[j]))
        out = []
        for k in (1, 2):
            left = (zmat, zmat)
            for j in range(6):
                left = ma(left, scale(q[j], mul(power(u, j),
                                      (pow(j+k+1, -1, p), 0))))
            out.append(mul(determinant(left), power(au, -6)))
        return out

    def pe(f, u):
        g, h = f
        return eval2([(int(g[i]), int(h[i]))
                      for i in range(max(len(g), len(h)))], u)

    x = nmod_poly([0, 1], p)
    z, o = nmod_poly([], p), nmod_poly([1], p)
    basis, polys = (o, z), [(z, z), (z, z)]
    points = [(u, v) for v in range(3) for u in range(p)
              if eval2(aa, (u, v)) != zero]
    assert len(points) >= 219
    for u in points[:211]:
        result = values(u)
        bi = inv(pe(basis, u))
        for k in range(2):
            polys[k] = ma(polys[k], scale(basis,
                       mul(sub(result[k], pe(polys[k], u)), bi)))
        basis = mm(basis, (x-u[0], nmod_poly([-u[1]], p)))
    for u in points[211:219]:
        assert values(u) == [pe(f, u) for f in polys]
    assert all(f[1].is_zero() for f in polys)
    f, g = (poly[0] for poly in polys)
    assert [f.degree(), g.degree()] == [210, 210]
    leads = [int(f[210]), int(g[210])]
    assert leads == [pow(7, -21, p), pow(8, -21, p)] == [79, 30]
    assert f.gcd(g).is_one()
    print("quintic: degrees (210,210), leads (79,30), gcd 1;"
          " 211 degree-2 interpolation points and 8 independent checks")


if __name__ == "__main__":
    assert A.gcd(A.derivative()).is_one() and A.gcd(B).is_one()
    quartic_drop()
    quintic()
