"""Exact two-row Jacobi obstruction for four silent pure weights, over QQ."""
import sympy as S
X,a=S.symbols('X a')
K=S.QQ.frac_field(a)
J4=lambda t:42*t**4-84*t**3+56*t*t-14*t+1
J5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t*t-18*t+1)
assert S.Poly(J4(X),X).gcd(S.Poly(J5(X),X)).is_one
Q,r=S.div(J5(X)*J4(a)-J4(X)*J5(a),X-a,X)
assert r==0
Q=S.Poly(Q/(132*J4(a)),X,domain=K)
assert Q.LC()==1 and Q.degree()==4
coeff=[Q.nth(i) for i in range(4)]
L=S.Poly(-(X**3+coeff[3]*X**2+coeff[2]*X+coeff[1])/coeff[0],X,domain=K)
assert (L*S.Poly(X,X,domain=K)).rem(Q).is_one
I=S.Poly(S.integrate(X*Q.as_expr(),(X,0,X)),X,domain=K)
J=S.Poly(J4(X),X,domain=K)
known_nonzero=S.Poly(J4(a)*S.cancel(coeff[0]).as_numer_denom()[0],a,domain=S.QQ)
def leading_numerator(row):
    n,d=S.cancel(row.nth(3)).as_numer_denom()
    N,D=[S.Poly(x,a,domain=S.QQ) for x in [n,d]]
    assert not N.is_zero and S.rem(known_nonzero**D.degree(),D).is_zero
    return N
for degree in [1,2,3]:
    A=leading_numerator((J*L**degree).rem(Q))
    B=leading_numerator((I*L**(degree+1)).rem(Q))
    u,v,g=A.gcdex(B)
    assert g.is_one and u*A+v*B==g
    print(f"d={degree}: cubic coefficient numerator degrees {A.degree()}, {B.degree()}; exact Bezout one.")
