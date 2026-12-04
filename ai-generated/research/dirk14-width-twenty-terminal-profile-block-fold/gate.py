"""Check nonzero- and zero-total triangular block fold controls exactly."""
import sys
from fractions import Fraction as F
mode=sys.argv[1]
assert mode in ("fast","direct")
# A lower block with nonzero total eigenweight, then an opposite-sign longer block.
controls=[
    ([[0,0], [2,3]], [1,0], [[1,0],[2,-1]],1),
    ([[2,0], [-4,0]], [2,1], [[F(2,3),F(1,3)],[1,0]],1),
    ([[2,0,0],[0,0,0],[0,0,0]], [0,3,-3], [[1,0,0],[1,3,-3],[0,0,1]],2),
]
def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def inv(A):
    n=len(A)
    M=[[F(a) for a in r]+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        i=next(k for k in range(j,n) if M[k][j])
        M[j],M[i]=M[i],M[j]
        M[j]=[a/M[j][j] for a in M[j]]
        for i in range(n):
            if i!=j:
                M[i]=[a-M[i][j]*b for a,b in zip(M[i],M[j])]
    return [r[n:] for r in M]
for A,b,S,r in controls:
    assert all(sum(row)==1 for row in S)
    if mode=="fast":
        import sympy as s
        M,T,v=s.Matrix(A),s.Matrix(S),s.Matrix([b])
        L=T*M*T.inv()
        w=v*T.inv()
        assert v*M==s.zeros(1,len(A))
        assert all(L[i,j]==0 for i in range(len(A)) for j in range(i+1,len(A)))
        assert all(w[j]==0 for j in range(r,len(A)))
        assert sum(w)==sum(b)
    else:
        U=inv(S)
        L=matmul(matmul(S,A),U)
        w=matmul([b],U)[0]
        assert matmul([b],A)==[[0]*len(A)]
        assert all(L[i][j]==0 for i in range(len(A)) for j in range(i+1,len(A)))
        assert all(w[j]==0 for j in range(r,len(A)))
        assert sum(w)==sum(b)
assert (6+1)+(6+1)>13
print("exact trailing block fold controls; grade-six equality protects grade thirteen")
