"""Coefficient-only identities for the actual nonflat proper repeat."""
from sympy import symbols, Rational as Q, integrate, cancel
x,v,n,u,s=symbols('x v n u s')
J=lambda p:integrate(p.expand(),x)
q=x-v
U=u+s*x
beta=n*(Q(1,4)-s)
lam=1+s; lam2=1+2*s
P2=x*x-v*x+v*v/5
p0=n*x*P2
M4=cancel((J(p0)-U*p0)/beta)
M=q*M4
V=q*p0
JV=J(V); JJ=J(JV)
L1=q*(Q(6,5)*U-x/10)
L=q*(Q(2,5)*(2*x-v)*U+x*(6*v-7*x)/30)
W1=x/10-U/5
Phi=(3*x-v)*U/10-x*x/15+v*x/20
TM=q*(U*U-(lam*q+U)*W1+lam2*Phi)/beta
JM=J(M)
assert cancel(JJ-n*x**3*q**3/30) == 0
assert cancel(JV-p0*L1-Q(6,5)*beta*q*M4) == 0
assert cancel(JJ+p0*L-Q(2,5)*beta*q*(v-2*x)*M4) == 0
assert cancel(J(J(p0))-q*(p0*W1-beta*M4/5)) == 0
assert cancel(Phi*P2-x**3*q/120-beta*(v-3*x)*M4/(10*n*x)) == 0
assert cancel(J(J(M4))-(lam2*J(J(J(p0)))-U*J(J(p0)))/beta) == 0
A=-TM*q
B=M*L1-JM*q+TM*V
C=JM*V-M*JV
res=cancel(A*JJ**2-B*L*JJ+C*L**2+beta*M**2*x**2*q**4/30)
assert res == 0
print("shape primitives, exact adjusted polynomial ratios, and universal beta eliminant")
