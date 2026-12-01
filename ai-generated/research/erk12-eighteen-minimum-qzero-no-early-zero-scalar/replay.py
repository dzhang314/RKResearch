"""Homogeneous rank certificate for no exterior numeric zero before the first completion."""
from itertools import combinations, permutations
from functools import reduce
from math import isqrt

D = [-1, 20, -120, 300, -330, 132]


def value(coeffs, x, p):
    result = 0
    for q in reversed(coeffs):
        result = (result*x+q) % p
    return result


def add(a, b, p):
    assert len(a) == len(b)
    return [(x+y) % p for x, y in zip(a, b)]


def mul(a, b, p):
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return c


def scale(a, s, p):
    return [s*x % p for x in a]


def dot(a, b, p):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a,b)) % p


def rref(rows, p):
    """Exact row reduction; return independent pivot columns and residue rows."""
    a = [row[:] for row in rows]
    pivots = []
    for j in range(len(a[0])):
        r = len(pivots)
        k = next((i for i in range(r,len(a)) if a[i][j] % p), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        a[r] = scale(a[r],pow(a[r][j],-1,p),p)
        for i in range(len(a)):
            if i != r:
                a[i] = add(a[i],scale(a[r],-a[i][j],p),p)
        pivots.append(j)
    return pivots,a


def determinant(a, p):
    n = len(a)
    assert all(len(row) == n for row in a)
    result = 0
    for order in permutations(range(n)):
        inversions = sum(order[i] > order[j] for i in range(n)
                         for j in range(i+1,n))
        prod = (-1)**inversions
        for i,j in enumerate(order):
            prod = prod*a[i][j] % p
        result += prod
    return result % p


def kernel2(rows, p):
    pivots, reduced = rref(rows,p)
    assert len(pivots) == 3
    pivot_det = determinant([[row[j] for j in pivots] for row in rows],p)
    assert pivot_det != 0
    free = [j for j in range(5) if j not in pivots]
    basis = []
    for j in free:
        v = [0]*5
        v[j] = 1
        for i,b in enumerate(pivots):
            v[b] = -reduced[i][j] % p
        assert all(not dot(row,v,p) for row in rows)
        basis.append(v)
    return basis


def check(p):
    assert all(p % d != 0 for d in range(2,isqrt(p)+1))
    assert p > 7 and 132 % p != 0
    roots = [x for x in range(p) if value(D,x,p) == 0]
    assert len(roots) == 5 and 0 not in roots and 1 not in roots
    JD = [0] + [q*pow(j+1,-1,p) % p for j,q in enumerate(D)]
    JXD = [0,0] + [q*pow(j+2,-1,p) % p for j,q in enumerate(D)]
    count = 0
    for a,b in permutations(roots,2):
        def U(x,j):
            return pow(x,j+2,p)*pow(j+2,-1,p) % p
        def V(x,j):
            return (pow(x,j+3,p)*pow(j+3,-1,p) - a*U(x,j)) % p
        rows = [
            [U(a,j) for j in range(5)],
            [(pow(a,j+1,p)*pow(j+1,-1,p) +
              (value(JD,a,p) if j == 0 else 0)) % p for j in range(5)],
            [(V(a,j)*value(JXD,b,p)-V(b,j)*value(JXD,a,p)) % p for j in range(5)],
        ]
        K = kernel2(rows,p)

        def lower(x):
            return [(x-a)*value(row,x,p) % p for row in K]
        def lifted(x):
            return [sum(v*U(x,j) for j,v in enumerate(row)) % p for row in K]

        cubics = []
        for x,y,z in combinations((x for x in roots if x != a),3):
            parts = [scale(mul(lifted(u),mul(lower(v),lower(w),p),p),w-v,p)
                     for u,v,w in ((x,y,z),(y,z,x),(z,x,y))]
            C = reduce(lambda e,f:add(e,f,p),parts)
            assert len(C) == 4
            # A separate scalar 3-by-3 determinant agrees at four affine
            # points and at infinity. In homogeneous coordinates C_j is the
            # coefficient of U^(3-j) V^j.
            for UV in [(1,t) for t in range(4)] + [(0,1)]:
                direct = []
                for v in (x,y,z):
                    lo = dot(lower(v),UV,p)
                    direct.append([dot(lifted(v),UV,p),lo,v*lo % p])
                u,v = UV
                assert determinant(direct,p) == sum(
                    q*pow(u,3-j,p)*pow(v,j,p) for j,q in enumerate(C)) % p
            cubics.append(C)
        rank = len(rref(cubics,p)[0])
        assert rank == 4, (p,a,b,'homogeneous cubic span')
        assert determinant(cubics,p), (p,a,b,'independent cubic determinant')
        count += 1
    assert count == 20
    print(f"prime={p} D roots={roots}; ordered pairs={count}")
    print("three constant equations rank 3; four homogeneous cubic rows rank 4 in every pair")


if __name__ == "__main__":
    check(181)
    check(491)
