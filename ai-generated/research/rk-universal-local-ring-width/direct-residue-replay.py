"""Exact stage-by-stage construction and powered CRT patch over Z/n.

This checks actual tableaux, not just dimensions. The Boolean/Newton
coordinates of the order-three and order-four feasible modules are as
in README.md. No numerical optimizers or floating-point arithmetic.
"""
from itertools import product
from math import gcd
from sympy import Matrix, eye, factorint, gcdex
from sympy.matrices.normalforms import hermite_normal_form


def weights(A, p, n):
    if not A:
        return []
    c = [sum(row) % n for row in A]
    ac = [sum(a*x for a, x in zip(row, c)) % n for row in A]
    ac2 = [sum(a*x*x for a, x in zip(row, c)) % n for row in A]
    aac = [sum(a*x for a, x in zip(row, ac)) % n for row in A]
    rows = [[1, x, x*x % n, y, x**3 % n, x*y % n, z, w]
            for x, y, z, w in zip(c, ac, ac2, aac)]
    count = (0, 1, 2, 4, 8)[p]
    return [v[:count] for v in rows]


def newton(row, p, n):
    if p <= 2:
        return row
    _, x, x2, y, *rest = row
    if p == 3:
        return [row[0], x, y, (x2-x) % n]
    x3, xy, z, w = rest
    return [row[0], x, y, xy, w, (x2-x) % n,
            (x3-3*x2+2*x) % n, (z-y) % n]


def ideals(p, n):
    I, J = gcd(2, n), gcd(6, n)
    return {1: [1], 2: [1, 1], 3: [1, 1, 1, I],
            4: [1, 1, 1, 1, 1, I, J, I]}[p]


def residue(row, p, n, ell):
    pairs = list(zip(newton(row, p, n), ideals(p, n)))
    assert all(x % g == 0 for x, g in pairs)
    return tuple((x//g) % ell for x, g in pairs if (n//g) % ell == 0)


def dim(p, n, ell):
    return sum((n//g) % ell == 0 for g in ideals(p, n))


def rank(rows, ell):
    piv = {}
    for row in rows:
        row = [x % ell for x in row]
        for j in range(len(row)):
            v = row[j]
            if not v:
                continue
            if j in piv:
                row = [(x-v*y) % ell for x, y in zip(row, piv[j])]
            else:
                inv = pow(v, -1, ell)
                piv[j] = [x*inv % ell for x in row]
                break
    return len(piv)


def root(z, p, n):
    if p == 1:
        return [1]
    x = z[0]
    if p == 2:
        return [1, x]
    y = z[1]
    if p == 3:
        return [1, x, x*x % n, y]
    zb, w = z[2:]
    return [1, x, x*x % n, y, x**3 % n, x*y % n, zb, w]


def idempotent(n, q):
    off = n//q
    return off*pow(off, -1, q) % n


def basis_at_prime(n, ell, q, pmax):
    """Construct over Z/n using one principal scaling 1-a (the CRT
    idempotent here), selecting only actual available root profiles."""
    e = idempotent(n, q)
    A = []
    counts = []
    for p in range(1, pmax+1):
        old = len(A)
        old_rows = weights(A, p-1, n) if p > 1 else []
        rows = [residue(v,p,n,ell) for v in weights(A,p,n)]
        assert rank(rows,ell) == old
        wanted = dim(p,n,ell)
        appended = []
        # First try sparse vectors, then finite exhaustive candidates.
        sparse = [tuple(0 for _ in range(old))]
        for i in range(old):
            for v in range(1,q):
                sparse.append(tuple(v if j == i else 0 for j in range(old)))
        from itertools import chain
        for b0 in chain(sparse, product(range(q), repeat=old)):
            if len(rows) == wanted:
                break
            b = [e*v % n for v in b0]
            z = [sum(b[i]*old_rows[i][k] for i in range(old)) % n
                 for k in range(len(old_rows[0]) if old_rows else 0)]
            r = residue(root(z,p,n),p,n,ell)
            if rank(rows+[r],ell) > len(rows):
                rows.append(r)
                appended.append(b)
        assert len(rows) == wanted,(n,ell,p,len(rows),wanted)
        k = len(appended)
        A = [row+[0]*k for row in A] + [row+[0]*k for row in appended]
        actual = [residue(v,p,n,ell) for v in weights(A,p,n)]
        assert actual == rows and rank(actual,ell) == len(A)
        counts.append(len(A))
    return A, counts


def patch(n, models, prime_powers, p):
    """Use non-idempotent CRT inputs, then their powered Bezout selectors."""
    N = max(map(len,models))
    padded = [([r+[0]*(N-len(A)) for r in A] +
               [[0]*N for _ in range(N-len(A))]) for A in models]
    radical = 1
    for ell,q in prime_powers:
        radical *= ell
    d = p-1
    C = [[0]*N for _ in range(N)]
    for k, ((ell,q), A) in enumerate(zip(prime_powers,padded)):
        # This e is congruent at every maximal ideal but need not be idempotent.
        e = (idempotent(n,q)+(k+1)*radical) % n
        x, y, g = gcdex(e**d,(1-e)**d)
        assert g == 1
        h = int(e**d*x) % n
        for i in range(N):
            for j in range(N):
                C[i][j] = (C[i][j]+h*A[i][j]) % n
    for (ell,_), A in zip(prime_powers,padded):
        assert [residue(v,p,n,ell) for v in weights(C,p,n)] == [
                residue(v,p,n,ell) for v in weights(A,p,n)]
    assert all(C[i][j] == 0 for i in range(N) for j in range(i,N))
    return C


def verify_global(A,p,n):
    rows = [newton(v,p,n) for v in weights(A,p,n)]
    d = len(rows[0])
    H = hermite_normal_form(Matrix(rows).T.row_join(n*eye(d)))
    from math import prod
    assert abs(int(H.det())) == prod(ideals(p,n)),(n,p,H)
    return len(A)


for n in (6,10,12,15,18,20,24,28,30,36,40,45,60,72,84,90,105):
    qs = [(int(ell),int(ell**k)) for ell,k in factorint(n).items()]
    allwidths=[]
    for p in (3,4):
        models=[]
        widths=[]
        for ell,q in qs:
            A, counts = basis_at_prime(n,ell,q,p)
            models.append(A)
            widths.append(counts[-1])
        C=patch(n,models,qs,p)
        w=verify_global(C,p,n)
        assert w==max(widths)
        allwidths.append((widths,w))
    print(f"Z/{n}: local widths / simultaneous widths U3,U4 = {allwidths}")
print("Verified 34 optimal actual ERK tableaux and all intrinsic residue matches.")
