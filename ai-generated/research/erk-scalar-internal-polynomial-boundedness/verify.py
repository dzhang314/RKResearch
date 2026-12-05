#!/usr/bin/env python3
"""Exact symbolic checks of the scalar internal-polynomial theorem and examples."""
import sympy as S
z=S.Symbol("z")
L=S.Symbol("L",positive=True)
n=S.Symbol("n",positive=True)
def equal(A,B):
    if isinstance(A,S.MatrixBase):
        assert all(S.expand(a-b)==0 for a,b in zip(A,B))
    else:
        assert S.expand(A-B)==0
def polynomials(A,b):
    s=A.rows
    U=S.Matrix.hstack(*[A**j*S.ones(s,1)for j in range(s)])
    V=S.Matrix.vstack(*[b*A**(s-1-j)for j in range(s)])
    J=S.zeros(s)
    for i in range(s-1):J[i+1,i]=1
    r=b*U
    T=S.zeros(s)
    for i in range(s):
        for j in range(i+1):T[i,j]=r[s-1-i+j]
    equal(A*U,U*J)
    equal(V*A,J*V)
    equal(V*U,T)
    for i in range(s):
        equal(U[i,i]*V[i,i],r[s-1])
    equal(U[:,s-1]*V[0,:],U[s-1,s-1]*r[s-1]*S.eye(s)[:,s-1]*S.eye(s)[0,:])
    P=U*S.Matrix([z**j for j in range(s)])
    W=S.Matrix([[z**(s-1-j) for j in range(s)]])*V
    return P.applyfunc(S.expand),W.applyfunc(S.expand),r
for s in range(2,6):
    A=S.zeros(s)
    for i in range(s):
        for j in range(i):A[i,j]=S.Symbol(f"a{i+1}{j+1}")
    b=S.Matrix([[S.Symbol(f"b{i+1}") for i in range(s)]])
    polynomials(A,b)
print("Symbolic AU=UJ, VA=JV, VU=T, diagonal and top shift identities pass for s=2..5.")

for s in range(3,9):
    A=S.zeros(s)
    A[1,0]=1/L
    A[2,0]=-L**2; A[2,1]=L**2
    for i in range(3,s):A[i,i-1]=1
    r=[S.Symbol(f"r{i+1}") for i in range(s)]
    b=[S.S.Zero]*s
    for i in range(s-1,1,-1):b[i]=(r[i]-sum(b[i+2:]))/L
    b[1]=L*(r[1]-sum(b[3:]))
    b[0]=r[0]-sum(b[1:])
    P,W,rr=polynomials(A,S.Matrix([b]))
    exact=S.Matrix([1,1+z/L]+[sum(z**j for j in range(i-2))+L*z**(i-1) for i in range(3,s+1)])
    equal(P,exact)
    equal(rr,S.Matrix([r]))
    for i in range(2,s):
        equal(W[i],sum(b[j]*z**(j-i) for j in range(i,s)))
    equal(W[1],b[1]+z*L**2*W[2])
    equal(W[0],b[0]+z*(W[1]/L-L**2*W[2]))
    for i in range(s):
        # All Laurent exponents in coefficients of W are <=1.
        for term in S.expand(W[i]).as_ordered_terms():
            assert term.as_powers_dict().get(L,0)<=1
print("Fixed arbitrary full-degree R sharp quadratic family passes for s=3..8.")

A=S.Matrix([[0,0,0,0],[1/n**2,0,0,0],[n-n**2,n**2,0,0],[n**5-n**2,-n**5,n**2,0]])
b=S.Matrix([[0,0,n,1/n**2]])
P,W,r=polynomials(A,b)
equal(P,S.Matrix([1,1+z/n**2,1+n*z+z*z,1+n*n*z**3]))
equal(W,S.Matrix([[(n*n-1)*z+(n-n*n)*z*z+z**3,n*n*z*z,n+z,1/n**2]]))
equal(r,S.Matrix([[n+1/n**2,n*n,n,1]]))
print("Unbounded R example: H=n², M=n⁵, top coefficient 1, exact polynomials pass.")
A=S.Matrix([[0,0,0],[0,0,0],[L,-L,0]])
P,W,r=polynomials(A,S.Matrix([[1,0,0]]))
equal(P,S.ones(3,1));equal(W,S.Matrix([[1,0,0]]))
print("Degenerate-degree counterexample: constant joint polynomials despite coefficient divergence.")
