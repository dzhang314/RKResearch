"""Exact old-marker orientation at a shared scalar zero."""
from sympy import Poly, QQ, CRootOf, symbols, Rational as QR, oo
from sympy.polys.matrices import DomainMatrix
from poly import ev,inter,add,sub,mul,sc,J,hull,card,quot,read
X=symbols('X')
U=2112*X**6-19008*X**5+61860*X**4-88641*X**3+53130*X**2-5376*X-4088
assert Poly(U,X).is_irreducible and Poly(U,X).count_roots(-oo,0)==1
assert Poly(U,X).count_roots(-QR(202,1000),-QR(1,5))==1
r=CRootOf(U,0);K=QQ.algebraic_field(r)
I,O=K.one,K.zero;s=K.from_sympy(r)
sites=[I,O,-I,1-s,-2*I]
B=hull(sites)
D=inter(sites,[O,I/2688,653*I/924,O,O])
intg=lambda p:ev(J(p),I)
mom=lambda p,k:sum((t/(j+k+1)for j,t in enumerate(p)),O)
M=[[mom(B,i+1+j)for j in range(4)]+[mom(D,i+1),mom(D,i+2)]for i in range(5)]
L=DomainMatrix(M,(5,6),K);assert L.rank()==5
vec=L.nullspace().to_list()[0]
norm=vec[-1];assert norm!=O
P3=[t/norm for t in vec[:4]]
Q1=[vec[-2]/norm,I]
xi=-Q1[0]
assert xi!=O and all(ev(Q1,t)!=O for t in sites)
S=add(mul(B,P3),mul(Q1,D))
assert all(mom(S,j+1)==O for j in range(5))
XS=mul([O,I],S)
C=quot(XS,Q1);r0=ev(XS,xi)
assert r0!=O
th=intg(C)/r0
assert xi!=I and xi!=-I and xi!=-2*I
print("old marker: exact positive-Gram linear cofactor and live remaining Cauchy target")
