"""Exact replay using the original, checksummed finite-algebra samplers."""
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    H = run_path(str(Path(__file__).resolve().parent.parent /
                     "rk-tree-stump-finite-algebra-lift/replay.py"))
Q, Algebra, trees, mm, mv = (H[k] for k in ("Q", "Algebra", "trees", "mm", "mv"))
prod = H["prod"]

def check(B, sampler, P):
    D = [[Q(((i+2)*(j+3)+i*j*j)%11-5,3)
          for j in range(B.d)] for i in range(B.d)]
    @lru_cache(None)
    def sample(q):
        return sampler(B, q)

    # Sparse rows of one actual tableau, and sparse reconstruction operators.
    A, groups, R = [], {}, [{} for _ in range(B.d)]
    reconstructions = {}
    def add_batch(n):
        # All groups in a batch use the *same* prior reconstruction.
        # Reuse any common sample points across their reconstructions.
        bands = [(0,1)]
        L = 1
        while L < P-1:
            if n and n % (L+1) == 0:
                bands.append((L,min(2*L+1,P-1)))
            L = 2*L+1
        points = {}
        for L, upper in bands:
            for q, sign in ([(upper, 1)] if L == 0 else [(upper, 1), (L, -1)]):
                X, E = sample(q)
                for j, x in enumerate(X):
                    w = points.setdefault(tuple(x), {}).setdefault(L,[Q(0)]*B.d)
                    for k in range(B.d):
                        w[k] += sign*E[k][j]
        G = {L:[{} for _ in range(B.d)] for L,_ in bands}
        for x, ws in points.items():
            if not any(any(w) for w in ws.values()):
                continue
            factors = mm([[Q(1), *x]], D)[0]
            row = {}
            for k, factor in enumerate(factors):
                for i, a in R[k].items():
                    row[i] = row.get(i, 0) + factor*a
            row = {i: a for i,a in row.items() if a}
            assert all(i < len(A) for i in row)
            for L,w in ws.items():
                for k, a in enumerate(w):
                    if a:
                        G[L][k][len(A)] = a
            A.append(row)
        for L,_ in bands:
            groups[n,L] = G[L]

    for n in range(P):
        add_batch(n)
        p = n+1
        selected = [groups[n,0]]
        L = 1
        while L < p-1:
            period = L+1
            selected.append(groups[(p-1)//period*period,L])
            L = 2*L+1
        R = [{} for _ in range(B.d)]
        for G in selected:
            for k, row in enumerate(G):
                for j,a in row.items():
                    R[k][j] = R[k].get(j,0)+a
        reconstructions[p] = R

    # Compare every reconstruction on every tree in its prefix.
    T, order = trees(P)
    direct, out = {}, {}
    num = 0
    for t in T:
        v = B.one
        factors = []
        for u in t:
            v = B.mul(v,mv(D,direct[u]))
            factors.append([sum(a*out[u][j] for j,a in row.items()) for row in A])
        direct[t] = v
        out[t] = [prod(f[i] for f in factors) for i in range(len(A))]
        for p in range(order[t],P+1):
            exact = [sum(a*out[t][j] for j,a in row.items())
                     for row in reconstructions[p]]
            assert exact == v, (P, t, p, exact, v)
            num += 1
    return len(A), sum(len(sample(q)[0]) for q in range(P)), num

def dual(i,j):
    return None if i+j >= 2 else (i+j,1)
def quadratic(i,j):
    return ((i+j)%2, 2 if i+j == 2 else 1)
def line(B,q):
    X = [[Q(i)] for i in range(q+1)]
    V = H["coeff_matrix"](q+1)
    values = [B.power(B.basis[1],j) for j in range(q+1)]
    E = mm(list(map(list,zip(*values))),V)
    return X, E

total = 0
for name,B,sampler,orders in (
    ("dual-number algebra", Algebra(2,dual), line, (3,5,8,10)),
    ("quadratic field", Algebra(2,quadratic), line, (3,5,8,10)),
    ("two nilpotent generators", Algebra(4,H["split_product"]), H["split_curves"], (4,6,8)),
    ("nonsplit nonmonogenic", Algebra(6,H["nonsplit_product"]), H["nonsplit_curves"], (3,5,7)),
):
    for p in orders:
        s,old,n = check(B,sampler,p)
        total += n
        print(f"{name}, p={p}: {s} stages, old {old}; {n} algebra-valued prefix checks")
print("Total checks:",total)

def nested_count(P):
    return 2+sum(min(2*(n & -n),P) for n in range(1,P))
for P in range(2,2049):
    k = (P-1).bit_length()
    assert nested_count(P) <= P*(k+1)+2
    if P == 1<<k:
        assert nested_count(P) == P*k+2
    # Check live batches and exact band endpoints.
    L=1
    while L<P-1:
        for p in range(L+2,P+1):
            n=(p-1)//(L+1)*(L+1)
            assert 0<n<p<=n+L+1
        L=2*L+1
print("Schedule bounds and batch validity checked for P=2..2048.")
for P in (16,32,64,128,256,512,1024):
    print(f"P={P}: {nested_count(P)} nested rows versus {P*(P+1)//2} original layered rows (C=1)")
