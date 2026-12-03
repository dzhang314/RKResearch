from pathlib import Path
from hashlib import sha256
from itertools import combinations
import sympy as S

here=Path(__file__).resolve().parents[1]
for name,pin in (
    ("dirk14-degree-seven-c2-two-anchor-single-overlap-cap",
     "ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"),
    ("dirk14-causal-clock-quotient-strict-flag",
     "702f0ff5ca7bd730bb43f6450870e57d9dad8ed0aec008457c05c02b5487457d"),
    ("dirk14-eight-old-diffuse-d2-origin-return-cap",
     "d3b29f301c0d2ccab43869695592181f94f179f4ef15820a9fb25d6b974f6723"),
    ("dirk14-eight-old-diffuse-d2-three-before-return-cap",
     "f7cb99c950386dba8286d6a00d106c9e89906335f4d09e2a955630364a63ee3f"),
    ("dirk14-eight-old-diffuse-d2-four-before-return-cap",
     "a722787b4d7c5a643950fec7dcebc187d06bd51bc4206690f42cb96c58b306f5"),
    ("dirk14-eight-old-diffuse-d2-separated-five-cap",
     "ad26b4c8fbba8134000fd88a7e3ad1ff82bcc955c6c3a9c1ea11e1daadcced96"),
):
    assert sha256((here/name/"README.md").read_bytes()).hexdigest()==pin

X=S.Symbol("X")
Q=S.Rational
J=lambda n:S.Poly(S.jacobi(n,1,1,2*X-1),X).monic()
for n in (4,6):
    for j in range(n):
        assert S.integrate(X*(1-X)*J(n).as_expr()*X**j,(X,0,1))==0
a=[(Q(l),Q(r))for l,r in [
    (".11747233",".11747235"),(".35738423",".35738426"),
    (".64261574",".64261577"),(".88252765",".88252767"),
]]
v=[(Q(l),Q(r))for l,r in [
    (".06412992",".06412994"),(".20414990",".20414992"),
    (".39535038",".39535040"),(".60464960",".60464962"),
    (".79585008",".79585010"),(".93587006",".93587009"),
]]
for n,L,T in ((4,a,(Q(1,20),Q(1,20))),(6,v,(Q(".10570112"),Q(".10570113")))):
    assert len(L)==n and all(J(n).count_roots(i,j)==1 for i,j in L)
    for (l,r),(a,b) in combinations(L,2):
        assert r<a
        lo,hi=(1-b)/(1-l),(1-a)/(1-r)
        assert T[1]<lo or hi<T[0]
U=S.Poly(-100*X**3+87*X**2-27*X+2,X)
assert U.count_roots(Q(".08"),Q(".12"))==1
assert U.count_roots(Q(".10570112"),Q(".10570113"))==1
print("Fixed interior Cauchy r and actual next u miss every degree-four and degree-six Jacobi clock ratio.")

# The raw zero-return repair is a causal shear, not a rooted-tableau identity.
a,w0,w1=S.symbols("a w0 w1",nonzero=True)
x=S.symbols("x",nonzero=True)
W=S.Matrix([w0,w1,0])
H=S.Matrix([0,w1,1])
L=S.diag(0,x,0)
U=S.Matrix([[a,0,0],[0,1,0],[1-a,0,1]])
M=S.Matrix(3,3,lambda i,j:S.Symbol(f"m{i}{j}") if j<=i else 0)
N=U*M*U.inv()
assert U*L==L*U and U*H==H
assert U.T*S.ones(3,1)==S.ones(3,1)
assert all(N[i,j]==0 for i in range(3)for j in range(i+1,3))
for j in range(6):
    assert (N*L**j*U*W-L**(j+1)*U*W/(j+1)-
            U*(M*L**j*W-L**(j+1)*W/(j+1))).applyfunc(S.cancel)==S.zeros(3,1)
for j in range(3):
    assert (N*L**j*U*H-U*M*L**j*H).applyfunc(S.cancel)==S.zeros(3,1)
print("Zero-weight return normalization: exact causal shear retains all six raw scalars and three marks.")

B=(X-1)*(X-2)*(X-3)*(X-4)*(X-5)
P=S.cancel(B/(X-1))
T=X*(X-1)*P**2
assert S.cancel(T-(X*B**2/(X-1)))==0
assert S.degree(S.cancel(T/B),X)==5
for j in (1,2,3):
    assert S.degree(X**j*T,X)<=13 and S.integrate(X**j*T,(X,0,1))<0
print("Actual BP5 monomial test kills both origin entries and stays within scalar degree thirteen.")
