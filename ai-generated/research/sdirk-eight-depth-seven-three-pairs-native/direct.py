#!/usr/bin/env python3
"""Independent exact scalar reflection and original signed three-row checks."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product


def integrate(coefs):
    return sum(c / (i + 1) for i, c in enumerate(coefs))


def literal(word):
    coefs = [Q(1)]
    for kind, arg in word:
        # Direct ordinary Volterra integral or direct clock multiplication.
        out = [-arg * c for c in coefs] + [Q(0)]
        for j, c in enumerate(coefs):
            out[j+1] += c / (j+1) if kind == 'hop' else c
        coefs = out
    return integrate(coefs)


def scalar():
    out = sha256()
    count = 0
    for alphabet in (
        (('hop', Q(-2,3)), ('hop', Q(1,4)), ('mark', Q(3,5))),
        (('hop', Q(1,9)), ('mark', Q(0)), ('mark', Q(7,3))),
    ):
        for n in range(8):
            for word in product(alphabet, repeat=n):
                other = [(k, a if k == 'hop' else 1-a) for k, a in reversed(word)]
                sign = (-1) ** sum(k == 'mark' for k, _ in word)
                f = literal(word)
                assert f == sign * literal(other)
                out.update(f'{f};'.encode())
                count += 1
    print('literal polynomial words, lengths 0..7:', count, out.hexdigest())


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def vec(A, x):
    return [dot(row, x) for row in A]


def times(a, b):
    return [x*y for x, y in zip(a, b)]


def stencils():
    out = sha256()
    total = silent = unsuppressed_skip = exact = 0
    for g, t, q, bu, bz, mode in product(
        map(Q, [-2,1]), (Q(-1), Q(2,3), Q(3,2)), (Q(-3,5), Q(4)),
        (Q(-1,2), Q(2)), (Q(-3), Q(1)), range(4),
    ):
        N = [[Q(0)] * 8 for _ in range(8)]
        for i in range(1,8):
            N[i][i-1] = Q((-1)**i * (i+1), i)
            for j in range(1,i-1):
                N[i][j] = Q((i+2*j+mode)%5-2, i+1)
        v = q*bu
        B = g*g+2*g*t-t*t
        E = 4*t*g*g-B*(2*g-t)
        slope = 2*g*g*t*(3*t-2*g)
        if mode == 3 and not slope:
            # The paid equation's slope can vanish; never discard its constant.
            bk = Q(5,7)
        else:
            bk = (Q(0), v/(2*t), Q(-7,5), v*E/slope if slope else Q(0))[mode]
        b = [Q((7*j+mode)%6-3, j+1) for j in range(5)]+[bk,bu,bz]
        N[7][6] = t*bu/bz
        N[6][5] = q
        N[7][5] = (2*t*bk-v)/bz
        for j, h in ((5,2*t),(6,t),(7,Q(0))):
            N[j][0] = 1-2*g-h-sum(N[j][1:])
        A = [[n+(g if i == j else 0) for j,n in enumerate(row)] for i,row in enumerate(N)]
        c = list(map(sum,A))
        H = [1-g-x for x in c]
        assert H[5:] == [2*t,t,0]
        M = list(zip(*N))
        Y = [1-x for x in c]
        d = [2*x-y for x,y in zip(vec(list(zip(*A)),times(Y,b)),times(Y,times(Y,b)))]
        assert vec(M,b)[5:] == times(H,b)[5:]
        assert vec(M,vec(M,b))[5] == v*t
        # The undivided original quadratic-row discrepancy, before setting it to zero.
        raw = g*g*H[5]*d[5]-B*vec(M,d)[5]
        assert raw == t*(v*E-slope*bk)
        if mode == 3 and slope:
            assert raw == 0
            exact += 1
        n5 = [Q(1)]*8
        for _ in range(5):
            n5 = vec(N,n5)
        n7 = vec(N,vec(N,n5))
        mark = dot(b,vec(N,times([x-c[6] for x in c],n5)))
        tall = dot(b,n7)
        assert tall != 0 and v*(-mark) == 2*t*bk*tall
        if raw == 0:
            assert g*g*(3*t-2*g)*(-mark) == E*tall
        total += 1
        silent += bk == 0
        unsuppressed_skip += N[7][5] != 0
        out.update(f'{raw},{mark},{tall};'.encode())
    print('literal 8-row stencils (not order-eight tableaux):', total,
          'silent carrier', silent, 'nonzero sink skip', unsuppressed_skip,
          'constructed zero residual', exact, out.hexdigest())


if __name__ == '__main__':
    scalar()
    stencils()
