"""Symbolic rank-one arithmetic. All divisions are by nonzero marked/clock pivots."""
from sympy import Matrix, Poly, expand, simplify, symbols
X, r, u, z, h0, hr, hu, hz, b0, br, bu = symbols("X r u z h0 hr hu hz b0 br bu")
C=Matrix([[1,1,1],[0,r,u],[0,r**2,u**2]])
L=C.inv()*Matrix([0,0,1])
assert simplify(sum(L)) == 0
assert simplify(r*L[1]+u*L[2]) == 0
assert simplify(r**2*L[1]+u**2*L[2]) == 1
assert simplify(r**3*L[1]+u**3*L[2]-(r+u)) == 0
for d in range(4):
    f=sum(y*X**j for j,y in enumerate(symbols(f"f0:{d+1}")))
    g=Poly(f-f.subs(X,z),X).div(Poly(X-z,X))
    assert g[1].is_zero
    T=(r-z)*g[0].as_expr()+f.subs(X,z)
    assert simplify(T.subs(X,r)-f.subs(X,r)) == 0
    assert Poly(T,X).degree() <= max(d-1,0)
    assert expand((X-z)*T-((r-z)*(f-f.subs(X,z))+(X-z)*f.subs(X,z))) == 0
H=Matrix([0,hr,hu,h0,hz])
Q=Matrix([(x-z)/(r-z) for x in [0,r,u,symbols("v"),z]])
assert H[4]*Q[4] == 0
U=Matrix([0,0,hu*(Q[2]-1),h0*(Q[3]-1),0])*Matrix([[*L,0,0]])
assert all(U[i,j] == 0 for i in range(5) for j in range(i+1,5))
print("raw three-donor scalar functional, causal support, and divided-difference degree loss")
