"""Exact old-horizon scale, matched silent observation, and dead-carrier minor."""
import sympy as s
F=s.Rational
Y,l,t,h,xi=s.symbols('Y ell t h xi')
C=l*l-4*l+1
T=-l*(l+1)/C
P=lambda z:z*z*(z-1)**2
g=(t-l)*P(t)/P(l)
om=(P(t)-g*s.diff(P(l),l))/P(l)
q=om*(1-l)/(1-t)
be=l*l*(t-l)/(1-t)
b=[Y**j-F(2,j+1)*Y for j in (2,3,4)]
Os=[[(f.subs(Y,v)-be*w*f.subs(Y,1)).subs(t,T)for f in b]for v,w in ((l,1),(t,q))]
M=lambda i,j:s.factor(Os[0][i]*Os[1][j]-Os[0][j]*Os[1][i])
A=l**3-14*l*l+8*l-1
B=21*l*l-11*l+1
common=l**3*(l-2)*(l-1)**3*(l+1)/C**4
assert s.factor(M(0,1)+common*A/2)==0
assert s.factor(M(0,2)-2*common*(l+1)*B/5)==0
assert s.resultant(A,B,l)==-12
print('actual two-donor restrictions at the possible matched third row have rank two (resultant −12)')
sigma=Y*(Y-h)*(Y-xi)
c=s.symbols('c')
I=lambda f,z:s.integrate(f,(Y,0,z))
assert s.factor(I(sigma,h).subs(xi,2*h*h/(3*c+h))-h**4*(h-c)/(4*(3*c+h)))==0
f=Y*(Y-l);j=Y*f
assert s.factor(I(f,t)*I(j,l)-I(j,t)*I(f,l)-l**3*t*t*(t-l)**2/24)==0
print('true horizon primitive and dead-carrier second-row minor verified without a sign assumption')
