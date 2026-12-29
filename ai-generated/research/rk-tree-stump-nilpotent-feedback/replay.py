"""Exact multiproduct and nilpotent feedback replay."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    H=run_path(str(Path(__file__).resolve().parent.parent /
                   "rk-tree-stump-finite-algebra-lift/replay.py"))
Q,trees,mm,mv,coeff,prod=(H[k] for k in ("Q","trees","mm","mv","coeff_matrix","prod"))

def dm(u,v):
    a,b=u; c,d=v
    return [a*c,a*d+b*c]

def mul(u,v):
    return [u[0]*v[0]]+dm(u[1:],v[1:])

def weights(A,T):
    w={}
    for t in T:
        factors=[[sum(a*w[u][j] for j,a in row.items()) for row in A] for u in t]
        w[t]=[prod(f[i] for f in factors) for i in range(len(A))]
    return w

def direct(D,T):
    w={}
    for t in T:
        v=[Q(1),Q(1),Q(0)]
        for u in t:
            v=mul(v,mv(D,w[u]))
        w[t]=v
    return w

def sampler(p):
    # Multiproducts of up to p-1 linear polynomials in epsilon.
    X=[[Q(1),Q(i)] for i in range(p)]
    E=coeff(p)[:2]
    return X,E

checks=0
for p in range(2,9):
    X,E=sampler(p)
    for n in range(p):
        for seed in range(9):
            vs=[[Q((i+seed)%7-3,2),Q((i*i+seed*2)%5-3,3)] for i in range(n)]
            v=[Q(1),Q(0)]
            for w in vs:
                v=dm(v,w)
            got=mv(E,[prod(mv(X,w)[j] for w in vs) for j in range(p)])
            assert got==v
            checks+=2
print("Exact dual-number multiproduct coordinate checks:",checks)

# Upstream is the scalar algebra, D0=1.
# Downstream dual numbers, G(a)=(2a,0), T(b,c)=(0,b).
# Nilpotent feedback filtration S,(epsilon),0, height 2.
# D1=(1,2,1) is a unit in the full algebra; the height-one ideal
# therefore equals the full algebra, which is nonsplit.
D=[[Q(1),Q(0),Q(0)],[Q(2),Q(0),Q(0)],[Q(0),Q(1),Q(0)]]
assert mv(D,[Q(1),Q(1),Q(0)])==[1,2,1]
# Leaf and two bushes generate the full algebraic weight span.
v1=[1,1,0];v2=[1,2,1];v3=[1,4,4]
det=(v2[1]-v1[1])*(v3[2]-v1[2])-(v2[2]-v1[2])*(v3[1]-v1[1])
assert det==1
checks=0
for p in (3,5,7,9):
    X,E=sampler(p)
    T,_=trees(p)
    A=[{}]+[{i-1:Q(1)} for i in range(1,p)] # p exact scalar Picard stages
    C=mm(mm(X,[[Q(0),Q(0)],[Q(1),Q(0)]]),E)
    U=mv(X,[Q(2),Q(0)])
    # Initial downstream block represents leaf correctly; next two
    # blocks read upstream and the previous downstream block.
    full=A+[{} for _ in X]+[
        {p-1:U[k],**{p+(i-1)*p+j:v for j,v in enumerate(C[k]) if v}}
        for i in (1,2) for k in range(p)]
    assert len(full)==4*p
    assert all(j<i for i,row in enumerate(full) for j in row)
    for a in (Q(0),Q(1,3),Q(-2)):
        actual=[{**row,i:row.get(i,Q(0))+a} for i,row in enumerate(full)]
        ref=[[D[i][j]+(a if i==j else 0) for j in range(3)] for i in range(3)]
        w=weights(actual,T); target=direct(ref,T)
        for t in T:
            got=[w[t][p-1]]+mv(E,w[t][-p:])
            assert got==target[t],(p,a,t,got,target[t])
            checks+=3
    print(f"Persistent nonsplit p={p}: {4*p} stages, {len(T)} trees, three common diagonals")
print("Nilpotent-feedback algebra-coordinate checks:",checks)
