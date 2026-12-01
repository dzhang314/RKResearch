"""Reduced early-zero square, exact on both split residue fields."""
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


def test(p):
    roots = [x for x in range(p) if value(D,x,p) == 0]
    assert len(roots)==5 and 132 % p != 0
    JXD = [0,0] + [q*pow(j+2,-1,p) % p for j,q in enumerate(D)]
    leaders=[]; pivots={}
    for a,b in permutations(roots,2):
        def U(x,j):
            return pow(x,j+2,p)*pow(j+2,-1,p)%p
        def V(x,j):
            return (pow(x,j+3,p)*pow(j+3,-1,p)-a*U(x,j))%p
        rows=[
            [U(a,j) for j in range(5)],
            [(V(a,j)*value(JXD,b,p)-V(b,j)*value(JXD,a,p))%p for j in range(5)]]
        pressure,reduced=rref(rows,p)
        assert len(pressure)==2
        pivots[tuple(pressure)]=pivots.get(tuple(pressure),0)+1
        K=[]
        for k in range(5):
            if k in pressure:continue
            row=[0]*5
            row[k]=1
            for m,s in enumerate(pressure):row[s]=-reduced[m][k]%p
            K.append(row)
        def entries(x):
            return [[sum(v*U(x,j) for j,v in enumerate(row))%p,
                    -x*(x-a)*value(row,x,p)%p] for row in K]
        cubics=[]
        for marks in combinations((t for t in roots if t!=a),3):
            m=[entries(x) for x in marks]
            terms=[]
            for q in permutations(range(3)):
                sign=(-1)**sum(q[i]>q[j] for i in range(3) for j in range(i+1,3))
                terms.append(reduce(lambda u,v:mul(u,v,p),(m[i][q[i]] for i in range(3)),[sign%p]))
            cubics.append(reduce(lambda u,v:add(u,v,p),terms))
        det=determinant(cubics,p)
        assert det != 0, (p,a,b)
        leaders.append(det)
        # Independent old-pencil comparison (five root evaluations
        # give an invertible Vandermonde on the five quotient rows).
        for k in [0,1,2,3,p-7,p-1]:
            full=[[U(x,j)-k*x*(x-a)*pow(x,j,p) for j in range(5)] for x in roots]+[rows[1]]
            restricted=[[p0+k*p1 for p0,p1 in entries(x)] for x in roots if x!=a]
            assert len(rref(full,p)[0])==2+len(rref(restricted,p)[0])
            for marks,cubic in zip(combinations((x for x in roots if x!=a),3),cubics):
                explicit=[[c0+k*c1 for c0,c1 in entries(x)] for x in marks]
                assert value(cubic,k,p)==determinant(explicit,p)
    assert pivots=={(0,1):20}
    print(p, 'ordered pairs',len(leaders),'pivots',pivots,'cubic coefficient determinants',leaders)
for p in [181,491]:test(p)
