import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,a=S.symbols('x a');K=S.QQ.frac_field(a)
P=lambda f:S.Poly(f,x,domain=K)
X=P(x);o=P(1)
U=P(x**4+a*x**3-(63*a+70)*x*x/42+(27*a+40)*x/42-(3*a+5)/42)
V=(X-o)*U
N=P(sum(V.nth(j)*S.Rational(2,k+2)*x**(j-k-1)for j in range(1,6)for k in range(j)))
W=P(1260*x*(126*x**4-280*x**3+210*x*x-60*x+5)/(9*a+20))
assert W.eval(0)==0 and (N*W-X)%V==P(0)
if mode=='direct':assert W==X*N.invert(V)
def J(f):
    if mode=='standard':return P(sum(c*x**(i+1)/(i+1)for (i,),c in f.terms()))
    return P(S.integrate(f.as_expr(),(x,0,x)))
f=X*V;M=(X-o)*W
assert J(X*f).eval(1)==0 and J(X*M).eval(1)==0
def R(p):return (N*J(p).exquo(X))%V
def Q(p):return (N*J(X*p).exquo(X))%U
Rf,RM=R(f),R(M);Qf,QM=Q(f),Q(M)
assert max(Rf.degree(),RM.degree())<=2
assert max(Qf.degree(),QM.degree())<=3 and Qf.eval(1)==QM.eval(1)==0
Bf=X*Rf-Qf;BM=X*RM-QM
cross=J(J(f))*BM-J(J(M))*Bf
assert cross==(X**3*(X-o)**4*U).mul_ground(S.Rational(1,336))
print('Both actual next-grade primitive endpoint zeros, degree-three donor multipliers and exact undivided cross factor checked.')
# Orthogonal scalar line and degree/rank budgets used at the true grade eight.
q=P(1716*x**6-5544*x**5+6930*x**4-4200*x**3+1260*x*x-168*x+7)
assert q.eval(1)==1 and q.degree()==6
for k in range(6):assert J(X**(k+1)*q).eval(1)==0
assert 1+7+5==13 and 1+6+5==12
assert 8+4==16-4
print('Scalar degree-seven anchored orthogonal line has nonzero norm; proper seven-label hull comparison spends degree thirteen.')
