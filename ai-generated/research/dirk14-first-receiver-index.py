"""Index and operator audit for the written bound; does not solve the order conditions."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

# Rooted tree size counts using the multiset-of-children recurrence.
counts=[0,1]
for n in range(2,15):
    ways=[1]+[0]*(n-1)
    for k in range(1,n):
        ways=[sum(ways[r-k*m]*comb(counts[k]+m-1,m) for m in range(1+r//k)) for r in range(n)]
    counts.append(ways[n-1])
assert sum(counts)==53272, counts
# Every possible exterior/child size and pair of incomparable bottom children.
for n in range(1,15):
    for u in range(1,n):
        assert (u-1<=6) or (n-u<=6)
        assert (u-1<=6) or (n-u<=6 and u>=8)
        for v in range(1,n-u):
            assert u<=7 or v<=7
# Prefix and suffix conventions, with row one allowed as j.
assert all(20-h+1<=6 for h in range(15,21))
h=14; I=list(range(15,21)); S=list(range(h,21))
assert len(I)==6 and len(S)==7 and I==S[1:]
for j in range(1,h):
    A=[[F(i*23+k+2,3) if 1<=k<=i and (k!=j or i in [j,14,16,19]) else F(0)
        for k in range(21)] for i in range(21)]
    U=[F(i==j) if i<=h else F(i-2,19) for i in range(21)]
    a=A[j][j]
    e=[F(k==j) for k in range(21)]
    w=[U[k]-e[k] for k in range(21)]
    z=[A[k][j]-a*e[k] for k in range(21)]
    v=[sum(A[k][l]*U[l] for l in range(21))-a*e[k] for k in range(21)]
    assert next(k for k,x in enumerate(z) if x)==h
    assert min(k for k,x in enumerate(v) if x)==h and v[h]==z[h]!=0
    assert all(w[i]==0 for i in range(h+1))
    # Include the receiver itself in an interpolation even for j=1.
    r=[F(k==h) for k in range(21)]
    M=[[A[i][k]+A[i][j]*(r[k]-e[k]) for k in range(21)] for i in range(21)]
    assert all(sum(X)==sum(Y) and X[j]==0 for X,Y in zip(M,A))
    assert all(not M[i][k] for i in range(1,21) if i!=j for k in range(i+1,21))
    assert M[h][h]!=A[h][h] and M[j][h]!=0
# All scalar monomial degrees in the integral transfer. No x^(14) test.
for g in range(7):
    for p in range(7):
        assert g+1+p<=13 and p+1<=7
        lhs=F(1,(g+1)*(g+p+2))
        rhs=(F(1,g+1)-F(1,g+p+2))/(p+1)
        assert lhs==rhs
# Independent tapped RK4 deletion, all rooted coefficients through grade 4.
old=[[0],[1,0],[0,4,-2],[0,0,2,0],[4,-8,4,4,0]]
A=[[F(a,4) for a in row+[0]*(5-len(row))] for row in old]
b=[F(i,6) for i in [1,0,2,2,1]]
v=[F(1,2),-1,F(1,2),0,0]
M=[[A[i][k]+A[i][1]*v[k] for k in range(5)] for i in range(5)]
assert M[2][2]==0 and M[2][0]==F(1,2) and M[4][1]==M[4][0]==0
trees=[[()]]
for n in range(2,6):
    allsmall=sum(trees,[])
    def size(t):return 1+sum(map(size,t))
    trees.append([U for k in range(1,n) for U in combinations_with_replacement(allsmall,k)
                  if size(U)==n])
def phi(M,t):
    from math import prod
    children=[phi(M,s) for s in t]
    return [prod(sum(x*y for x,y in zip(row,ch)) for ch in children) for row in M]
def out(M,t):return sum(x*y for x,y in zip(b,phi(M,t)))
diff=[sum(out(M,t)!=out(A,t) for t in T) for T in trees]
assert diff==[0,0,0,0,2] and [len(T) for T in trees]==[1,1,2,4,9]
print('pass: rooted counts',counts[1:],'; grade budgets, j=1..13, h=14, 49 primitive identity pairs, tapped RK4 discrepancy counts',diff)
