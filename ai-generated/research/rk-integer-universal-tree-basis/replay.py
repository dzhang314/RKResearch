"""Integer combinatorial stage matrix; exact symmetry lattice and Newton evaluation."""
from collections import Counter
from itertools import product
from math import comb, factorial, prod, gcd
from random import Random
from sympy import factorint

# A rooted tree is the sorted tuple of its direct child trees.
def enumerate_trees(p):
    leaf = ()
    trees = [leaf]
    grade = [1]
    bygrade = {1: [leaf]}
    for n in range(2,p+1):
        def child_lists(rem,start):
            if rem == 0:
                yield ()
                return
            for j in range(start,len(trees)):
                k = grade[j]
                if k > rem:
                    break
                for tail in child_lists(rem-k,j):
                    yield (trees[j],)+tail
        ls = list(child_lists(n-1,0))
        assert len(ls) == len(set(ls))
        bygrade[n] = ls
        trees += ls
        grade += [n]*len(ls)
    return trees, grade, bygrade


def build(p):
    T,g,bygrade = enumerate_trees(p)
    ix = {t:i for i,t in enumerate(T)}
    N = len(T)
    assert N == (1,2,4,8,17,37,85,200,486)[p-1]
    mult = [Counter(ix[u] for u in t) for t in T]
    D, A, sym = [], [], []
    for t,m in enumerate(mult):
        inds = list(m)
        dif = {}
        for k in product(*(range(m[v]+1) for v in inds)):
            children = tuple(T[v] for v,k0 in zip(inds,k) for _ in range(k0))
            j = ix[children]
            c = prod((-1)**(m[v]-k0)*comb(m[v],k0) for v,k0 in zip(inds,k))
            dif[j] = c
        assert dif[t] == 1 and all(j <= t for j in dif)
        D.append(dif)
        row = Counter()
        for v,k in m.items():
            for u,b in D[v].items():
                row[u] += k*b
        row = {u:v for u,v in row.items() if v}
        assert all(g[u] < g[t] for u in row)
        A.append(row)
        sym.append(prod(factorial(k)*sym[v]**k for v,k in m.items()))
    # Column evaluation: compute A Phi_w once for use in later columns.
    Wcol, AWcol = [], []
    for w,m in enumerate(mult):
        col = [prod(AWcol[x][t]**k for x,k in m.items()) for t in range(N)]
        Wcol.append(col)
        AWcol.append([sum(a*col[j] for j,a in row.items()) for row in A])
    B = [[sum(d*Wcol[w][j] for j,d in dif.items())
          for w in range(N)] for dif in D]
    G = []
    for u,row in enumerate(B):
        assert all(x%sym[u] == 0 for x in row),(p,u,row)
        assert row[u] == sym[u]
        assert all(row[w] == 0 for w in range(N) if g[w]<=g[u] and w!=u)
        G.append([x//sym[u] for x in row])
        assert G[u][u] == 1 and not any(G[u][:u])
    # Invert the unit upper triangular coordinate change by integer
    # substitution on arbitrary integer vectors and ensure equality.
    def coordinates(row):
        q=[]
        for j,x in enumerate(row):
            q.append(x-sum(q[i]*G[i][j] for i in range(j)))
        return q
    rng = Random(392+p)
    nold = sum(k < p for k in g)
    trials = 12 if p <= 7 else 5
    def ibinom(x,k):
        return comb(x,k) if x >= 0 else (-1)**k*comb(k-x-1,k)
    for _ in range(trials):
        a = [rng.randrange(-3,4) for _ in range(nold)]
        # Evaluate root inputs as arbitrary signed combinations of
        # earlier finite-difference weight vectors.
        z = [sum(a[v]*B[v][x] for v in range(nold))
             for x in range(nold)]
        rr = [prod(z[x]**k for x,k in m.items()) for m in mult]
        coeffs = [prod(ibinom(a[x],k) for x,k in m.items()) for m in mult]
        q = coordinates(rr)
        assert q == [coeffs[t]*sym[t] for t in range(N)]
        # The same identity can be evaluated in every residue ring.
        for n in (2,3,4,6,8,9,12,25,30,64,105):
            assert all((x-y)%n == 0 for x,y in zip(q,
                [coeffs[t]*sym[t] for t in range(N)]))
    det_factors = Counter()
    for v in sym:
        det_factors.update(factorint(v))
    local_widths = {}
    for n in (2,3,4,5,6,8,9,12,16,25,30,36,60,105):
        widths = [sum(gcd(n,v)%ell**k != 0 for v in sym)
                  for ell,k in factorint(n).items()]
        local_widths[n] = max(widths)
    # Independently normalize branch multiplicities over prime fields.
    def normalize(t,ell):
        m = Counter(normalize(u,ell) for u in t)
        return tuple(sorted(u for u,k in m.items() for _ in range(1+(k-1)%(ell-1))))
    for ell in (2,3,5,7):
        normal = {normalize(t,ell) for t in T}
        assert len(normal) == sum(v % ell != 0 for v in sym)
    if p<=5:
        # A second, direct integer-lattice index computation on the raw matrix.
        from sympy import Matrix, eye
        from sympy.matrices.normalforms import hermite_normal_form
        M = Matrix(Wcol).T
        for n in (2,3,4,6,8,9,12,25,30,64,105):
            H = hermite_normal_form(M.T.row_join(n*eye(N)))
            assert abs(int(H.det())) == prod(gcd(n,v) for v in sym)
    print(f"p={p}: {N} stages, {N*N} exact transformed entries; "
          f"{trials} signed Newton inputs; lattice index prime exponents {dict(sorted(det_factors.items()))}")
    print("  residue widths:",local_widths)
    return T,g,A,B,sym


for p in range(1,10):
    build(p)
print("All exact symmetry, triangularity, divisibility, Newton, finite-field normalization and lattice-index identities verified.")
