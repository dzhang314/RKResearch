"""Exact moment and degree accounting for the physical prefix-seven Hankel ingress."""
from sympy import QQ, Poly, Matrix, Rational, symbols, expand

T,s,p,r=symbols('T s p r')
Q=T*T-s*T+p
K=T*(T-1)
def J(f):
    pol=Poly(f,T)
    return sum(c/Rational(k+1)for (k,),c in pol.terms())
def m(k):
    return -Rational(1,(k+4)*(k+5))+s/((k+3)*(k+4))-p/((k+2)*(k+3))
for k in range(1,8):
    v=T**k*K*Q
    assert Poly(v,T).degree()==k+4<=11
    assert expand(J(v)-m(k))==0
# A genuine column cannot vanish; sign comes from the displayed squared integrand.
for k in range(1,5):
    v=T**(k+1)*(1-T)*Q*Q
    assert Poly(v,T).degree()==k+6<=10
    assert expand(J(v)+p*m(k)-s*m(k+1)+m(k+2))==0
H=Matrix(4,4,lambda i,j:m(i+j+1))
B=Matrix(3,3,lambda i,j:m(i+j+3))
X=Matrix([r*r,-2*r,1]);Y=Matrix([p,-s,1])
v=T**4*(1-T)*Q**2*(T-r)**2
assert Poly(v,T).degree()==11
assert expand((X.T*B*Y)[0]+J(v))==0
assert H[1:4,1:4]==B
print('Exact physical complementary moments j=1..7, including genuine original nodal integral range')
print('Column test degree ≤10 and tail-rank test degree 11 hold for every real r, including endpoints')
