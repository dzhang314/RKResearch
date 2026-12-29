"""Verify the local-cover injection in exact arithmetic, including inseparability."""
from itertools import product
from math import comb
from sympy import QQ, GF, symbols

def rank(rows, K):
    rows = [row[:] for row in rows]
    if not rows:
        return 0
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        v = rows[r][j]
        rows[r] = [a/v for a in rows[r]]
        for i in range(r+1,len(rows)):
            if rows[i][j]:
                v = rows[i][j]
                rows[i] = [a-v*b for a,b in zip(rows[i],rows[r])]
        r += 1
        if r == len(rows):
            break
    return r

def check(K, name, a, nodes, d, ell):
    # M(X)=X^2-a. Each normal form uses X^h M^s Y^alpha,
    # where h<2 and s+|alpha|<d.
    basis = [(h,s,alpha)
             for alpha in product(range(d),repeat=ell) if sum(alpha)<d
             for s in range(d-sum(alpha)) for h in range(2)]
    grid = list(product(nodes[:d],repeat=ell))
    rows = []
    for w in grid:
        cols=[]
        for h,s,alpha in basis:
            n=s+sum(alpha)
            c=K.one
            for q,e in zip(w,alpha):
                if e: c*=q**e
            # In the quotient by M^d, X^h M^n with n<d already has
            # ordinary degree strictly below 2d.
            poly=[K.zero]*(2*d)
            for j in range(n+1):
                poly[h+2*j] += c*K.convert(comb(n,j))*(-a)**(n-j)
            cols.append(poly)
        rows.extend(map(list,zip(*cols)))
    r=rank(rows,K)
    assert r==len(basis), (name,d,ell,r,len(basis))
    print(f"{name}: d={d}, extra directions={ell}, grid={len(grid)}, "
          f"basis dimension={len(basis)}, rank={r}")
    return r

K=GF(2).frac_field('t')
t=K.gens[0]
total=0
for d in (2,3,4):
    for ell in (1,2):
        total+=check(QQ,"Q, M=X^2-2",QQ(2),[QQ(i) for i in range(4)],d,ell)
        total+=check(K,"F2(t), M=X^2-t",t,[K.zero,K.one,t,t+K.one],d,ell)
print("Total independent normal-form basis columns:",total)
