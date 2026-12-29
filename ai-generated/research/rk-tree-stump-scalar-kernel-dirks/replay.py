"""Exact chronological quotient extension for arbitrary triangular
operators on Q[x]/(x^m), using one sampler block per kernel."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
with redirect_stdout(StringIO()):
    H = run_path(str(Path(__file__).resolve().parent.parent /
                     "rk-tree-stump-finite-algebra-lift/replay.py"))
Q, trees, mv, mm, coeff, prod = (H[k] for k in (
    "Q", "trees", "mv", "mm", "coeff_matrix", "prod"))

def execute(A,T):
    w={}
    for t in T:
        fs=[[sum(a*w[u][j] for j,a in row.items()) for row in A] for u in t]
        w[t]=[prod(f[i] for f in fs) for i in range(len(A))]
    return w

def mul(u,v,m):
    return [sum(u[i]*v[j-i] for i in range(j+1)) for j in range(m)]

def reference(D,T):
    m=len(D)
    w={}
    for t in T:
        v=[Q(1)]+[Q(0)]*(m-1)
        for u in t:
            v=mul(v,mv(D,w[u]),m)
        w[t]=v
    return w

def construction(D,p):
    # Explicitly shift the reference and upstream, add sampler rows,
    # and restore the diagonal. Only final original-matrix entries
    # are stored (the effects of the two shifts on old A cancel).
    A=[{0:D[0][0]}]
    E=[[Q(1)]]
    for m in range(2,len(D)+1):
        old=len(A)
        delta=D[m-1][m-1]
        G=[[D[i][j]-delta*(i==j) for j in range(m-1)] for i in range(m)]
        n=(m-1)*(p-1)+1
        X=[[Q(i)**j for j in range(m)] for i in range(n)]
        U=mm(mm(X,G),E)
        A += [{**{j:a for j,a in enumerate(row) if a},old+i:delta} for i,row in enumerate(U)]
        # Recover the first m coefficients of the sampled root
        # polynomial, padding with zero for p=1.
        V=coeff(n)
        E=[[Q(0)]*old+(V[i] if i<n else [Q(0)]*n) for i in range(m)]
    assert len(A)==len(D)+(p-1)*len(D)*(len(D)-1)//2
    assert all(j<=i for i,row in enumerate(A) for j in row)
    return A,E

checks=0
for m,p in ((2,1),(2,9),(3,7),(4,6),(5,5),(6,4)):
    T,_=trees(p)
    for seed in (0,1,2):
        D=[[Q((3*i+2*j+seed)%7-3,1+(i+j+seed)%3) if j<=i else Q(0)
            for j in range(m)] for i in range(m)]
        # Distinct diagonal entries, including an explicit stage.
        for i in range(m):
            D[i][i]=Q(i-seed,2)
        A,E=construction(D,p)
        w=execute(A,T)
        target=reference(D,T)
        for t in T:
            assert mv(E,w[t])==target[t],(m,p,seed,t,mv(E,w[t]),target[t])
            checks+=m
    print(f"m={m}, p={p}: {len(A)} stages, {len(T)} trees, three operators")
print("Exact quotient-tower algebra-coordinate checks:",checks)
