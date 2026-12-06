"""Silent added origin after the genuine first-five three-head mesh."""
import sympy as S
from sys import argv
mode=argv[1]
assert mode in ("standard","direct")
x,A,M,s=S.symbols("x A M s")
def eq(a,b): assert S.cancel(a-b)==0
def J(p):
    if mode=="standard":
        return p.integrate()
    return S.Poly(S.integrate(p.as_expr(),(x,0,x)),x,domain=p.domain)
K=S.QQ.frac_field(A,M); P=lambda v:S.Poly(v,x,domain=K); X=P(x); o=P(1)
a=A/2-M/14-S.Rational(19,7); b=(-6*A+M+18)/7
U=P(x**4+a*x**3+b*x*x+(-6*a/5-6*b/5-S.Rational(8,7))*x
    +2*a/5+3*b/10+S.Rational(3,7))
V=(X-o)*U
N=P(sum(U.nth(j)*x**(j-k-1)/S.Integer(k+2) for j in range(1,5) for k in range(j)))
Wnum=P(x*(840*(M+8)-1680*(3*M+34)*x+8400*(M+18)*x*x-4200*(M+38)*x**3+58800*x**4))
if mode=="standard":
    W=Wnum.mul_ground(1/(A*M))
else:
    W=X*(X-o)*(N*(X-o)).invert(U)
eq(U.nth(0),-(4*A-M-8)/70)
R=lambda p:(N*J(p).exquo(X))%U
RW,RXW,Rf,R0=map(lambda p:R(p).nth(0),(W,X*W,X*V,X*U))
eq(RW,(3*M+14)*(4*A-M-8)/(30*A*M))
eq(RXW,-(7*M+26)*(4*A-M-8)/(210*A*M))
eq(Rf,(4*A-M-8)*(49*A-28*M-124)/12348000)
mfix=-S.Rational(26,7)
afix=S.Rational(20,49)
eq(Rf.subs(M,mfix),(14*A-15)*(49*A-20)/43218000)
eq(U.nth(0).subs(M,mfix),-(14*A-15)/245)
eq(RW.subs({M:mfix,A:afix}),S.Rational(1,6))
eq(R0.subs({M:mfix,A:afix}),-S.Rational(13,21176820))
print("Dead mesh: two required zero multipliers force delta=1/6, but the actual scalar commutator forces delta=-1.")
K=S.QQ.frac_field(A,M,s); P=lambda v:S.Poly(v,x,domain=K); X=P(x); o=P(1)
K4=(s-7)*(s-6)*(s-5)*(s-4)
a=(A*s-7*A-M-12*s+228)/(12*(s-7))
b=(A*s-6*A-M-12*s+108)/((s-7)*(s-6))
c=6*(-6*a*s+42*a+b*s*s-13*b*s+42*b+40)/((s-7)*(s-6)*(s-5))
d=6*(-8*a*s+56*a+b*s*s-13*b*s+42*b+60)/K4
U=P(x**4+a*x**3+b*x*x+c*x+d); V=(X-o)*U
n=lambda k:S.rf(2,k)/S.rf(2-s,k)
N=P(sum(V.nth(j)*n(k)*x**(j-k-1)for j in range(1,6)for k in range(j)))
Q=P(2*(M+12*s-48)+3*(s-4)*(M+12*s-68)*x
       +(s-5)*(s-4)*(M+12*s-108)*x*x
       +(s-6)*(s-5)*(s-4)*(M+12*s-228)*x**3/12-K4*x**4)
if mode=="standard":
    W=X*Q.mul_ground(K4*(s-3)/(A*M*s*(s-1)))
else:
    W=X*N.invert(V)
L=A*(s-4)-M-12*s+48
eq(U.nth(0),2*L/K4)
R=lambda p:(N*J(p).exquo(X))%V
RW,RXW,Rf,R0=map(lambda p:R(p).nth(0),(W,X*W,X*V,X*U))
eq(RW,(M+12*s-28)*L/(5*A*M*(s-2)))
eq(RXW,(7*M+84*s-156)*L/(105*A*M*(s-2)*(s-1)))
mfix=S.Rational(156,7)-12*s
afix=-120/(21*s-49)
eq(L.subs(M,mfix),(7*A*s-28*A+180)/7)
eq(Rf.subs(M,mfix),-s*(s-1)*(7*A*s-28*A+180)*(21*A*s-49*A+120)/(735*K4**2*(s-3)*(s-2)))
eq(RW.subs({M:mfix,A:afix},simultaneous=True),-1/(3*(s-2)))
eq(R0.subs({M:mfix,A:afix},simultaneous=True),-480*s*(s-1)*(7*s-13)/(49*K4**2*(s-3)*(s-2)*(3*s-7)**2))
eq(mfix.subs(s,S.Rational(13,7)),0)
eq(21*s-49,7*(3*s-7))
print("Live mesh: the two origin multiplier zeros and nonzero reciprocal guards make the diagonal -1 impossible.")
