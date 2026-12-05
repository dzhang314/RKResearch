import sympy as S
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
x,a,s=S.symbols('x a s')
K=S.QQ.frac_field(a,s)
P=lambda f:S.Poly(f,x,domain=K)
X=P(x)
l=(s-7)*a
b=12*(l-10)/((s-7)*(s-6))
c=12*(3*l-40)/((s-7)*(s-6)*(s-5))
g=24*(l-15)/((s-7)*(s-6)*(s-5)*(s-4))
U=P(x**4+a*x**3+b*x*x+c*x+g);V=(X-P(1))*U
n=lambda k:S.rf(2,k)/S.rf(1-s,k)
N=P(sum(V.nth(j)*n(k)*x**(j-k-1)for j in range(1,6)for k in range(j)))
K4=(s-7)*(s-6)*(s-5)*(s-4)
K5=K4*(s-3)
Q=P(120+240*(s-4)*x+120*(s-5)*(s-4)*x*x
       +20*(s-6)*(s-5)*(s-4)*x**3+K4*x**4)
den=144*s*(s+1)*(l-20)
assert (N*Q.mul_ground(K5))%V==P(den)
if mode=='standard':
    W=X*Q.mul_ground(K5/den)
else:
    W=X*N.invert(V)
assert W==X*Q.mul_ground(K5/den) and W.degree()==5 and W.eval(0)==0
assert (N*W-X)%V==P(0)
print('Generic first-five head: exact guarded degree-four reciprocal identity; l−20 is the only extra inverse factor.')
def J(f):
    if mode=='standard':return P(sum(v*x**(i+1)/(i+1)for (i,),v in f.terms()))
    return P(S.integrate(f.as_expr(),(x,0,x)))
def R(f):return (N*J(f).exquo(X))%V
f=X*V;Rf=R(f);Rw=R(W);Rxw=R(X*W)
assert Rf.degree()<=2 and Rw.degree()==1 and Rxw.degree()<=2
assert S.cancel(Rxw.eval(0)-4*(l-15)/(21*(s-2)*(s-1)*(l-20)))==0
print('All needed degree-six primitive multipliers are quadratic-at-most; exact R_XW(0) nonzero guard verified.')
B=X*Rw-Rxw;G=J(J(W))
C=f*(J(W)*B-G*Rw)*B-(J(f)*B-G*Rf)*(W*B-G)
rhs=X**4*(X-P(1))**4*U**2
expected=5*(s-3)*K4*K4/(10584*s*(s-2)*(s-1)**2*(s+1)*(l-20)**2)
assert C==rhs.mul_ground(expected)
assert C.exquo(rhs)==P(expected)
print('Generic undivided sixth cross polynomial exact: nonzero guarded constant times X^4(X−1)^4 U^2.')
