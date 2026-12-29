"""Exact replay of height truncation and split downstream extension."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    H = run_path(str(Path(__file__).resolve().parent.parent /
                     "rk-tree-stump-finite-algebra-lift/replay.py"))
Q, trees, mm, mv, prod, coeff = (H[k] for k in
    ("Q", "trees", "mm", "mv", "prod", "coeff_matrix"))

def sparse(A):
    return [{j:a for j,a in enumerate(row) if a} for row in A]

def apply(A,v):
    return [sum(a*v[j] for j,a in row.items()) for row in A]

def weights(A,T):
    s=len(A)
    w={}
    for t in T:
        v=[apply(A,w[u]) for u in t]
        w[t]=[prod(col[i] for col in v) for i in range(s)]
    return w

def height(t):
    return max((1+height(u) for u in t),default=0)

def unroll(A,h):
    s=len(A)
    return [{} for _ in A]+[{(i-1)*s+j:a for j,a in row.items()}
                             for i in range(1,h+1) for row in A]

def append_split(A,U,C,p):
    s=len(A); d=len(C)
    return A+[{} for _ in C]+[
        {**{j:a for j,a in enumerate(U[k]) if a},
         **{s+(i-1)*d+j:a for j,a in enumerate(C[k]) if a}}
        for i in range(1,p) for k in range(d)]

def shifted(A,a):
    return [{**row,i:row.get(i,Q(0))+a} for i,row in enumerate(A)]

T,_=trees(8)
checks=0
for s in (1,2,4):
    for seed in range(4):
        A=sparse([[Q(((i+2)*(j+3)+seed*(i+j+1))%7-3,2)
                   for j in range(s)] for i in range(s)])
        orig=weights(A,T)
        for h in range(5):
            B=unroll(A,h); w=weights(B,T)
            assert all(j<i for i,row in enumerate(B) for j in row)
            for t in T:
                for i in range(h+1):
                    assert w[t][i*s:(i+1)*s]==(orig[t] if height(t)<=i else [0]*s)
                    checks+=s
print("Height truncation stage-coordinate checks:",checks)

# Upstream algebra Q times the dual numbers; height cutoff one.
# D0(a,b,c)=(0,a,a), so every non-leaf child with positive height
# is killed, but every bush has a nonzero dual component.
def mul0(u,v):
    a,b,c=u; x,y,z=v
    return [a*x,b*y,b*z+c*y]

def mul(u,v):
    return mul0(u[:3],v[:3])+[u[3]*v[3],u[4]*v[4]]

one=[Q(1),Q(1),Q(0),Q(1),Q(1)]
D0=[[Q(0),Q(0),Q(0)],[Q(1),Q(0),Q(0)],[Q(1),Q(0),Q(0)]]
G=[[Q(2),Q(-1),Q(3)],[Q(-2),Q(4),Q(1)]]
C=[[Q(1),Q(2)],[Q(3),Q(1)]]
D=[r+[Q(0)]*2 for r in D0]+[G[k]+C[k] for k in range(2)]

def direct(D,T):
    w={}
    for t in T:
        v=one
        for u in t:
            v=mul(v,mv(D,w[u]))
        w[t]=v
    return w

# Polynomial lift in product Q[X] x Q[X].
# L(v)=(b X, a(1+X)+c X^2). Evaluation at zero in the first
# component, value and derivative in the second, recover D0 v.
# The X and X^2 terms deliberately add spurious higher-degree
# components, so the sample matrix is not merely the direct ERK.
checks=0
for p in (3,5,7):
    T,_=trees(p)
    n=2*p-1; V=coeff(n)
    E=[V[0]+[Q(0)]*n,[Q(0)]*n+V[0],[Q(0)]*n+V[1]]
    X=[[Q(0),Q(i),Q(0)] for i in range(n)]+[
        [Q(1+i),Q(0),Q(i*i)] for i in range(n)]
    A=sparse(mm(X,E))
    A0=unroll(A,1); s=len(A0)
    R=[[Q(0)]*len(A)+row for row in E]
    U=mm(G,R)
    actual=append_split(A0,U,C,p)
    assert len(actual)==s+2*p
    assert all(j<i for i,row in enumerate(actual) for j in row)
    for a in (Q(0),Q(2,3),Q(-1)):
        Atest=shifted(actual,a)
        Dtest=[[D[i][j]+(a if i==j else 0) for j in range(5)] for i in range(5)]
        w=weights(Atest,T); target=direct(Dtest,T)
        for t in T:
            got=mv(R,w[t][:s])+w[t][-2:]
            assert got==target[t],(p,a,t,got,target[t])
            checks+=5
    print(f"Split extension p={p}: {len(actual)} stages, {len(T)} trees, three diagonal shifts")
print("Split extension algebra-coordinate checks:",checks)

# Verify the ideal recursion on the upstream-plus-split fixture using exact
# rational linear algebra. The two-dimensional split ideal persists.
def basis(vs):
    rows=[]
    for v in vs:
        v=list(v)
        for k,w in rows:
            a=v[k]
            v=[x-a*y for x,y in zip(v,w)]
        k=next((j for j,x in enumerate(v) if x),None)
        if k is not None:
            a=v[k]; rows.append((k,[x/a for x in v]))
    return [v for _,v in rows]

J=[[Q(i==j) for i in range(5)] for j in range(5)]
J0=J
dims=[len(J)]
for _ in range(5):
    J=basis([mul(v,mv(D,w)) for v in J0 for w in J])
    dims.append(len(J))
assert dims==[5,4,2,2,2,2]
assert all(v[:3]==[0,0,0] for v in J)
print("Persistent-height ideal dimensions:",dims)
