"""Exact orthogonal recurrence and signed Gram checks for the fourth high mark."""
from sympy import Matrix, Poly, Rational as Q, expand, factor, rem, symbols
X,p=symbols("X p");T=1-X;W=X*T
def I(v):
    return sum(c/Q(i+1)for (i,),c in Poly(v,X).terms())
J=[1,X-Q(1,2)]
beta=[]
for n in range(1,5):
    b=I(W*J[n]**2)/I(W*J[n-1]**2)
    beta.append(b)
    assert b>0
    J.append(expand((X-Q(1,2))*J[n]-b*J[n-1]))
    assert all(I(W*J[-1]*X**i)==0 for i in range(n+1))
assert beta[-1]==Q(2,33),(J[-1],beta)
assert J[-1]==X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
print("exact monic XT Jacobi recurrence, positive backward coefficients",*beta)
P2=X*X-X+p;H=66*p*p-18*p+1
D=Matrix(3,3,lambda i,j:I(W*P2*X**(i+j))).det()
assert factor(D-(7*p-1)*(42*p*p-14*p+1)/444528000)==0
assert rem(D-(42*p-17)/80681832000,H,p)==0
assert Poly(D,p).gcd(Poly(H,p)).degree()==0
print("symmetric-pair signed Gram determinant and primitive remainder are coprime")
