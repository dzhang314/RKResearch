#!/usr/bin/env python3
"""Nine-pool septuple contrast obstruction over the algebraic closure of F_103."""
from functools import reduce
from itertools import combinations, permutations
from math import comb, lcm

from flint import (
    fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx,
    nmod_mpoly_ctx, nmod_poly,
)

P = 103
X = nmod_poly([0,1], P)
C = nmod_mpoly_ctx.get(('u','v','x'), P)
u, v, x = C.gens()
z = 1-v
zero = C.constant(0)


def inv(k):
    return pow(k, -1, P)


def jacobi(n):
    r = (X*(1-X))**(n+1)
    for _ in range(n):
        r = r.derivative()
    f, rem = divmod(r, X*(1-X))
    assert rem.is_zero() and f.degree() == n
    return f*inv(int(f[n]))


def ev(f, t):
    return sum((int(c)*t**i for i,c in enumerate(f)), zero)


def exact(f, g):
    h, r = divmod(f, g)
    assert r == 0
    return h


def det(mat):
    if len(mat) == 1:
        return mat[0][0]
    return sum((
        (-1)**j*c*det([row[:j]+row[j+1:] for row in mat[1:]])
        for j,c in enumerate(mat[0]) if c != 0
    ), zero)


def cof(mat):
    return [(-1)**j*det([row[:j]+row[j+1:] for row in mat])
            for j in range(len(mat)+1)]


def gcd(forms):
    return reduce(lambda a,b: a.gcd(b), forms)


def build():
    A, B = jacobi(6), jacobi(7)
    assert A.gcd(B).is_one()
    assert all(sum(int(f[k])*inv((k+j+2)*(k+j+3)) for k in range(f.degree()+1)) % P == 0
               for f in (A,B) for j in range(f.degree()))
    Au, Az, Bu, Bz = ev(A,u), ev(A,z), ev(B,u), ev(B,z)
    mu = exact(u*Bu*Az-z*Au*Bz,z-u)
    nu = exact(Au*Bz-Az*Bu,z-u)
    W = exact(Bu*Bz*ev(A,x)+(mu+nu*x)*ev(B,x),(x-u)*(x-z))

    outer = [[u**k*inv(k+n+1) for k in range(5)] for n in (1,2)] + [
        [sum((
            (-1)**j*comb(k,j)*v**j*inv(j+n+1) for j in range(k+1)
        ), zero) for k in range(5)]
        for n in (1,2)
    ]
    raw = cof(outer)
    assert gcd(raw) == u*v
    coeff = [exact(f,u*v) for f in raw]
    q = sum((f*x**k for k,f in enumerate(coeff)),zero)
    tail = lambda n: (1-x**n)*inv(n)
    left = exact(sum((
        f*(x**(k+3)*inv(k+3)-u*x**(k+2)*inv(k+2))
        for k,f in enumerate(coeff)
    ),zero),x**2*(x-u)**2)
    right = exact(sum((
        f*(z*tail(k+1)-(1+z)*tail(k+2)+tail(k+3))
        for k,f in enumerate(coeff)
    ),zero),(x-1)**2*(x-z)**2)
    assert [f.degrees() for f in (W,q,left,right)] == [
        (6,6,6),(6,6,4),(5,6,3),(6,5,3)
    ]

    base = W.resultant(q,'x')
    weights = []
    for i in range(7):
        card = nmod_poly([1],P)
        for j in range(7):
            if i != j:
                card = card*(X-j)*inv((i-j) % P)
        weights.append(int(card[1]))
    linear = sum((
        k*W.resultant(q+j,'x') for j,k in enumerate(weights)
    ),zero)
    E = [base,linear,W.resultant(left,'x'),W.resultant(right,'x')]
    assert [f.degrees() for f in E] == [
        (60,60,0),(54,54,0),(48,54,0),(54,48,0)
    ]
    return B, nu, W, E


def specialize(f,a,K,F):
    out = [F(0)]*(f.degrees()[1]+1)
    powers = [a**i for i in range(f.degrees()[0]+1)]
    for (i,j,k),c in f.to_dict().items():
        assert k == 0
        out[j] += int(c)*powers[i]
    return K(out)


def projected_pairs(nu, forms):
    projected = [a.resultant(b,'v') for a,b in combinations(forms,2)]
    g = gcd(projected)
    assert g.degrees() == (768,0,0)
    vals = [0]*769
    for (i,j,k),c in g.to_dict().items():
        assert j == k == 0
        vals[i] = int(c)
    fs = nmod_poly(vals,P).factor()[1]
    assert sorted(f.degree() for f,_ in fs) == [1]*14+[4,4,6,20,20]
    mods = fmpz_mod_poly_ctx(P)
    pairs = []
    for f,_ in fs:
        F = fq_default_ctx(modulus=mods([int(c) for c in f]),
                           fq_type='FQ_NMOD',var='w')
        K = fq_default_poly_ctx(F)
        a = F.gen()
        assert sum((int(c)*a**i for i,c in enumerate(f)),F(0)) == 0
        if a == 0 or a == 1:
            continue
        g = gcd([specialize(f,a,K,F) for f in forms])
        assert not g.is_zero()
        for guard in (v,v-1,u+v-1,nu):
            d = specialize(guard,a,K,F)
            if d.is_zero():
                g = K(1)
                break
            while (h := g.gcd(d)).degree() > 0:
                g //= h
        if g.degree() > 0:
            assert f.degree() == 1 and g.degree() == 5
            roots = g.roots()
            assert len(roots) == 1 and roots[0][1] == 5
            pairs.append((int(a),int(roots[0][0])))
    assert sorted(pairs) == [(19,36),(32,59),(36,19),(59,32),(64,68),(65,65),(68,64)]
    print('projected gcd degree 768; 19 irreducible factors; seven admissible outer pairs')
    return pairs


def kernel(mat, dim, F):
    mat = [row[:] for row in mat]
    pivots = []
    for k in range(dim):
        found = next((j for j in range(len(pivots),len(mat)) if mat[j][k] != 0),None)
        if found is None:
            continue
        i = len(pivots)
        mat[i], mat[found] = mat[found], mat[i]
        p = mat[i][k]
        mat[i] = [a/p for a in mat[i]]
        for j in range(len(mat)):
            if j != i:
                c = mat[j][k]
                mat[j] = [a-c*b for a,b in zip(mat[j],mat[i])]
        pivots.append(k)
        if len(pivots) == len(mat):
            break
    out = []
    for k in range(dim):
        if k not in pivots:
            a = [F(0)]*dim
            a[k] = F(1)
            for j,i in enumerate(pivots):
                a[i] = -mat[j][k]
            out.append(a)
    return out


def tools(F):
    r = lambda k: F(inv(k))

    def outer(a,b):
        w = 1-b
        return [[a**k*r(k+n+1) for k in range(5)] for n in (1,2)] + [
            [sum((
                (-1)**j*comb(k,j)*w**j*r(j+n+1) for j in range(k+1)
            ),F(0)) for k in range(5)]
            for n in (1,2)
        ]

    def value(q,t):
        return sum((a*t**i for i,a in enumerate(q)),F(0))

    def left(q,a,t):
        return sum((
            c*(t**(k+3)*r(k+3)-a*t**(k+2)*r(k+2))
            for k,c in enumerate(q)
        ),F(0))

    def right(q,b,t):
        moment = lambda k: (1-t**k)*r(k)
        return sum((
            c*(b*moment(k+1)-(1+b)*moment(k+2)+moment(k+3))
            for k,c in enumerate(q)
        ),F(0))

    return outer, value, left, right


def split_independent(W, pairs):
    counts = 0
    for U,V in pairs:
        z0 = (1-V) % P
        arr = [0]*7
        for (i,j,k),c in W.to_dict().items():
            arr[k] = (arr[k]+int(c)*pow(U,i,P)*pow(V,j,P)) % P
        f = nmod_poly(arr,P)
        fac = f.factor()[1]
        assert f.degree() == 6 and all(m == 1 for _,m in fac)
        assert all(f(t) != 0 for t in (0,1,U,z0))
        degree = lcm(*(a.degree() for a,_ in fac))
        F = fq_default_ctx(P,degree,'w')
        K = fq_default_poly_ctx(F)
        nodes = [t for t,m in K([int(c) for c in f]).roots() if m == 1]
        assert len(nodes) == 6
        outer, val, _, _ = tools(F)
        base = kernel(outer(F(U),F(z0)),5,F)
        assert len(base) == 2
        for a,b in combinations(nodes,2):
            tests = [[val(q,t) for q in base] for t in (a,b)]
            assert not kernel(tests,len(base),F)
            counts += 1
    assert counts == 105
    print('independent outer fibres: 105 missing-root pairs, no quartic fit')


def split_dependent(B):
    F = fq_default_ctx(P,4,'w')
    K = fq_default_poly_ctx(F)
    nodes = [t for t,m in K([int(c) for c in B]).roots() if m == 1]
    assert len(nodes) == 7 and all(t != 0 and t != 1 for t in nodes)
    outer, val, left, right = tools(F)
    n1,n2 = 0,0
    for i,j in permutations(range(7),2):
        a,b = nodes[i],nodes[j]
        base = kernel(outer(a,b),5,F)
        I = sorted(set(range(7))-{i,j})
        for r in I:
            tests = [[val(q,nodes[r]) for q in base]]
            for c,d in permutations([k for k in I if k != r],2):
                add = [[left(q,a,nodes[c]) for q in base],
                       [right(q,b,nodes[d]) for q in base]]
                assert not kernel(tests+add,len(base),F)
                n1 += 1
        for r,s in combinations(I,2):
            tests = [[val(q,nodes[k]) for q in base] for k in (r,s)]
            for k in (k for k in I if k not in (r,s)):
                for f,t in ((left,a),(right,b)):
                    assert not kernel(tests+[[f(q,t,nodes[k]) for q in base]],len(base),F)
                    n2 += 1
    assert (n1,n2) == (2520,2520)
    print('both outer Jacobi roots: missing/contrast extra-node checks', n1, n2)


if __name__ == '__main__':
    B, nu, W, forms = build()
    split_independent(W, projected_pairs(nu, forms))
    split_dependent(B)
