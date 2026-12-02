"""Exact orthogonal kernel, contact square and guarded chronology algebra."""
import sympy as S
from math import comb
x,b=S.symbols('T b')
mom=lambda j:S.Rational(1,j+2)-S.Rational(1,j+3)
pol=[S.S.One]
def integrate(P):
    return sum(c*mom(j[0])for j,c in S.Poly(P,x).terms())
for n in range(1,6):
    C=S.Matrix(n,n,lambda j,k:mom(j+k))
    u=C.inv()*S.Matrix([-mom(n+j)for j in range(n)])
    pol.append(S.expand(x**n+sum(c*x**j for j,c in enumerate(u))))
    assert all(integrate(pol[-1]*x**j)==0 for j in range(n))
J4,J5=pol[-2:]
Ker=S.expand(sum(p*p.subs(x,b)/integrate(p*p)for p in pol[:5]))
assert S.expand((x-b)*Ker-(J5*J4.subs(x,b)-J4*J5.subs(x,b))/integrate(J4*J4))==0
assert all(S.expand(integrate(Ker*x**j)-b**j)==0 for j in range(5))
assert S.gcd(J4,J5)==S.gcd(J5,J5.subs(x,(1+x)/2))==1
ends=[S.Rational(u,100)for u in (0,12,22,31,49,51,69,79,88,100)]
assert all(J5.subs(x,ends[i])*J5.subs(x,ends[i+1])<0 for i in range(0,10,2))
print('True J5 distinct real contacts; exact reproducing kernel, Christoffel-Darboux and two gcds')

r,u=S.symbols('rho X')
P=u*(u-r)*(2*u-r)
assert S.expand(S.diff(P**2/(3*r*r),u)-P*((2*u/r-1)**2-S.Rational(1,3)))==0
assert S.expand(P.subs(u,0)**2/(3*r*r))==0
assert S.expand(S.integrate(P,(u,0,r/2))-r**4/32)==0
print('Actual square continuous adjoint and midpoint normalization')

j,A,B,C,K,v,c,L,a,beta=S.symbols('j A B C K v c L alpha beta')
R=S.Poly((j+2)*(A+B*(j+2)-v*(A+B*(j+1))-c)-K,j)
assert R.degree()==2 and R.eval(-2)==-K
n=S.symbols('n')
Q=S.Poly(K*(n-1)+c*n*(n-1)-A*K*n*n-B*K*n*(n-1),n)
assert Q.degree()==2 and Q.nth(0)==-K
U=S.Poly(n*K*(a*(1-n*L)+beta*(1-(n-1)*L))-C*(1-(n-1)*L)*(1-n*L),n)
assert U.degree()==2 and S.factor(U.nth(0)+C*(1+L))==0
assert S.expand(U.as_expr().subs(L,-1)/n-(K*(a*(1+n)+beta*n)-C*(1+n))).simplify()==0
print('Unequal fifth and sixth original affine transfer comparisons: exact')
