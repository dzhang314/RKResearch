"""Replay the causal same-clock quotient and the final exact diagonal conflict."""
from sympy import Matrix, Rational as Q, diag, expand, eye, ones, symbols, zeros


def causal_quotient(xs, U):
    n=len(xs)
    pivot,retain=[],[]
    X=diag(*xs)
    assert X*U==U*U.gauss_jordan_solve(X*U)[0]
    rows=[]
    for i,x in enumerate(xs):
        peers=[p for p in pivot if xs[p]==x]
        G=U[peers,:]
        v=U[i,:]
        if G.col_join(v).rank()>len(peers):
            pivot.append(i)
            continue
        retain.append(i)
        a=G.T.gauss_jordan_solve(v.T)[0] if peers else []
        row=eye(n)[i,:]
        for j,p in enumerate(peers):
            row-=a[j]*eye(n)[p,:]
        rows.append(row)
    T=Matrix.vstack(*rows)
    E=eye(n)[:,retain]
    X1=diag(*[xs[i] for i in retain])
    assert len(pivot)==U.cols and T*U==zeros(len(retain),U.cols)
    assert T*E==eye(len(retain)) and T*X==X1*T
    return pivot,retain,T,E,X1


# One clock group has two independent pivots interleaved with other labels.
xs=[0,2,-1,2,0,3,2,-1,2,4]
U=Matrix([
    [1,0,0,0], [0,1,0,0], [0,0,1,0], [0,1,0,0], [2,0,0,0],
    [0,0,0,0], [0,2,0,1], [0,0,4,0], [0,3,0,2], [0,0,0,0],
])
pv,rv,T,E,X=causal_quotient(xs,U)
assert pv==[0,1,2,6] and rv==[3,4,5,7,8,9]
# Build a lower triangular physical operator with a genuine inherited quotient.
n=len(xs)
P=eye(n)
U1=U*U[pv,:].inv()
for j,p in enumerate(pv):
    P[:,p]=U1[:,j]
assert P.is_lower and P.det()==1
B=Matrix(n,n,lambda i,j: Q(i+2*j+1,3) if j<=i and not (i in rv and j in pv) else 0)
A=P*B*P.inv()
Aa=T*A*E
assert A.is_lower and Aa.is_lower and T*A==Aa*T
assert Aa==B[rv,rv]
e=T*ones(n,1)
assert e[0]==0 and X[0,0]!=0  # a retained proper row can have zero quotient clock vector
assert X*e!=zeros(len(rv),1)
x,d,s=symbols("x d s")
e1=s*(d*x-x*x/2)
e2=s*(d*x*x-x**3/3)
assert expand(x*e1-e2)==-s*x**3/6
print("Earliest same-clock quotient pivots and triangular section preserve causal intertwining; zero retained entries do not evade the true diagonal conflict.")
