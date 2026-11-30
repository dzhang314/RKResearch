"""Two exact old high minors, with the tenth old clock free."""
from sympy import QQ, CRootOf, Poly, symbols
from sympy.polys.matrices import DomainMatrix
X,Y=symbols('X Y')
S=2112*X**6-19008*X**5+61860*X**4-88641*X**3+53130*X**2-5376*X-4088
assert Poly(S,X).is_irreducible
r=CRootOf(S,0);K=QQ.algebraic_field(r)
O,I=K.zero,K.one;s=K.from_sympy(r)
B4=Poly(1,X,domain=K)
for t in (O,I,-I,1-s):
    B4*=Poly.from_list([I,-t],gens=X,domain=K)
C=list(reversed(B4.rep.to_list()))
def mu(n):return sum((a/(i+n+1)for i,a in enumerate(C)),O)
def minor(y,ii):
    def m(n):return mu(n+1)-y*mu(n)
    D=[[m(i+k)for k in ii]for i in range(3)]
    D+=[[m(i+k+1)/(k+1)for k in ii]for i in range(2)]
    return DomainMatrix(D,(5,5),K).det()
Z=Poly(Y,Y,domain=K)
def f(v):return Poly.from_list([v],gens=Y,domain=K)
nodes=[i*I for i in range(6)]
def interp(inds):
    p=0*Z
    for i,t in enumerate(nodes):
        q=f(minor(t,inds))
        for j,u in enumerate(nodes):
            if j!=i:q=q*(Z-f(u))*f(I/(t-u))
        p+=q
    return p
A=interp([1,2,3,4,5])
B=interp([1,2,3,4,6])
assert A.degree()==B.degree()==5 and A.gcd(B).degree()==0
print("two exact degree-five high minors are coprime in the old sextic field")
