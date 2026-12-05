import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,a=S.symbols('x a');K=S.QQ.frac_field(a)
P=lambda f:S.Poly(f,x,domain=K)
X=P(x);o=P(1)
def J(f):
    if mode=='standard':return P(sum(c*x**(i+1)/(i+1) for (i,),c in f.terms()))
    return P(S.integrate(f.as_expr(),(x,0,x)))
U=P(x**4+a*x**3-(63*a+70)*x*x/42+(27*a+40)*x/42-(3*a+5)/42)
V=(X-o)*U
N=P(sum(V.nth(j)*S.Rational(2,k+2)*x**(j-k-1)for j in range(1,6)for k in range(j)))
L=sum((-1)**(7-i)*S.binomial(7,i)*S.binomial(7+i,i)*x**i for i in range(8))
H=P(x*S.diff(L,x))
for k in range(7):assert J(X**k*H).eval(1)==1
D=(N*H.exquo(X))%U
assert D==P(((81*a+149)-13*(33*a+64)*x+429*(a+2)*x*x)/315)
assert D.degree()<=2
W=P(1260*x*(126*x**4-280*x**3+210*x*x-60*x+5)/(9*a+20))
assert (N*W-X)%V==P(0) and W.eval(0)==0
if mode=='direct':assert W==X*N.invert(V)
f=X*V;M=(X-o)*W
R=lambda p:(N*J(p).exquo(X))%V
Rf,RM=R(f),R(M)
assert Rf.degree()<=2 and RM.degree()<=2
C=f*D*(D*J(M)-H*RM)-(D*J(f)-H*Rf)*(X-o)*(D*W-H)
Q=P(1859*x**4-3718*x**3+2535*x*x-676*x+20)
assert C==(X**2*(X-o)**2*U**2*Q).mul_ground(S.Rational(4,45))
print('Actual clock-one profile: degree-two denominator and first sixth cross identity, fixed quartic Q.')
# Scalar orthogonal plane at grade eight; (X-1)H is its endpoint-zero line.
S0=P(x*(1716*x**6-5544*x**5+6930*x**4-4200*x**3+1260*x*x-168*x+7))
assert S0.eval(0)==0 and S0.eval(1)==1
for k in range(6):
    assert J(X**k*S0).eval(1)==0
    assert J(X**k*(X-o)*H).eval(1)==0
assert J(X*M).eval(1)==0
Q3=(N*J(X*M).exquo(X))%U
assert Q3.degree()<=3 and Q3.eval(1)==0
F=D*J(J(M))-H*(X*RM-Q3)
Q2=P(572*x**4-1222*x**3+849*x*x-205*x+11)
assert F==(X*(X-o)*U*Q2).mul_ground(-14/(9*a+20))
print('Genuine grade-eight endpoint refund: scalar orthogonal plane and marked read produce fixed quartic R.')
q=S.Poly(Q.as_expr(),x,domain=S.QQ);r=S.Poly(Q2.as_expr(),x,domain=S.QQ)
if mode=='standard':
    assert q.gcd(r).degree()==0
    z=q.resultant(r)
else:
    rows=[([0]*i+q.all_coeffs()+[0]*(3-i))for i in range(4)]
    rows+=[([0]*i+r.all_coeffs()+[0]*(3-i))for i in range(4)]
    z=S.Matrix(rows).det()
assert z==37200734220560625
print('Exact nonzero resultant of both fixed fourth-degree polynomials: 37200734220560625.')
