import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x=S.symbols('x')
P=lambda f:S.Poly(S.cancel(f),x,domain=S.QQ)
X=P(x)
U=P(x**3-S.Rational(12,7)*x*x+S.Rational(6,7)*x-S.Rational(4,35))
N=P((42*x*x-44*x+9)/84)
W=P(-420*x*(x-1)*(5*x*x-5*x+1))
def J(f):
    if mode=='standard':
        return P(sum(c*x**(i+1)/(i+1) for (i,),c in f.terms()))
    return P(S.integrate(f.as_expr(),(x,0,x)))
assert all(J(X**(k+1)*U).eval(1)==0 for k in range(3))
y=S.symbols('y')
quot=S.cancel((U.as_expr().subs(x,y)-U.as_expr())/(y-x))
assert P(S.integrate(y*quot,(y,0,1)))==N
assert S.gcd(U,N)==P(1)
assert (N*W-X)%U==P(0) and W.degree()==4 and W.eval(0)==W.eval(1)==0
print('Dead explicit fourth: exact x-weight Gauss cubic, donor numerator and head interpolant.')
p=X*(X-1)*U
def R(f):return (N*J(f).exquo(X))%U
Rp=R(p)
assert Rp==P(-(15*x-14)/220500)
assert U.eval(S.Rational(14,15))==S.Rational(128,23625)
assert Rp.eval(0)!=0 and Rp.eval(1)!=0 and S.gcd(U,Rp)==P(1)
print('No interposed repeat before fifth: donor primitive multiplier has sole root 14/15, not any earlier label.')
Ap=X*Rp-R(X*p)
Aw=X*R(W)-R(X*W)
lhs=J(J(p))*Aw-J(J(W))*Ap
rhs=P(x**3*(x-1)**3*(35*x**3-60*x*x+30*x-4)/2940)
assert lhs==rhs
assert lhs.exquo(X**3*(X-1)**3*U)==P(S.Rational(1,84))
for s in range(6):
    assert 6+max(0,2-s)-4>max(0,3-s)
print('Fifth cross identity exact: x^3(x-1)^3 U/84, nonzero at the new proper label. Mixed rank guards checked.')
