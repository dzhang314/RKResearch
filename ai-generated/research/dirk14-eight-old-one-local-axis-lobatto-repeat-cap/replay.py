"""Exact post-repeat scalar and surviving marked residual, no pivot division."""
from sympy import Poly, Rational, cancel, symbols

t, mu, q = symbols("t mu q")


def J(p):
    return sum(a*t**(i+1)/(i+1) for (i,),a in Poly(p,t).terms())


def ck(a,b=0):
    assert not cancel(a-b)


C=t*(t-1)*(t*t-t+Rational(1,5))
L=mu*t*(10*t*t-12*t+3)
F=(t-1)/2
Q=-(t-1)/(50*mu)
R=t/5-Rational(3,10)
k=15*mu/2
ck(J(L)+L*F,k*C)
ck(J(C)+L*Q,C*R)
assert all(J(p).subs(t,1)==0 for p in [L,t*L,C,t*C])
b0=J(t*L)-t*J(L)
B=(t-1)*(5*t-2)/10
M=3*mu*(3*t-2)/2
ck(b0+L*B,C*M)
K0=J(t*C)-t*J(C)
K=-(t-1)*(2*t-1)/(150*mu)
D=-(t*t+3*t-3)/30
ck(K0+L*K,C*D)
g=Poly(M+q*B+(t-1)*(k+q*(F+R)+q*q*Q),q)
assert g.degree()==2
ck(g.nth(0)*K*K-g.nth(1)*D*K+g.nth(2)*D*D,
   -t*t*(t-1)**4/(1800*mu))
print("Exact Lobatto marks and flat nonendpoint repeats; true new scalar/marked determinant has only collision roots.")
