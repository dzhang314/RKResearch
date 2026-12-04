from itertools import combinations
import sympy as S
y,b,k,l,v,T=S.symbols('y b k l v T')
q=S.Rational
R=[S.Integer(1)]+[S.binomial(3,i)*S.prod(q(1,j)-b for j in range(2,i+2))for i in range(1,4)]
pi=y*sum(c*y**j for j,c in enumerate(R))
P=-k+sum((q(j,4-j)-k)*R[j]*y**j for j in range(1,4))+(q(1,5)-b)*R[3]*y**4
L=-k-q(1,3);U=L*k+((k+1)/6+L*b)*y
K=lambda F:S.integrate(F,y)-S.integrate(F,y).subs(y,0)
a=S.Poly(K(pi)-(k+b*y)*pi-y*P,y,k,b)
c=S.Poly(K(y*P)-U*pi-(L*y+y**2/6)*P,y,k,b)
assert a.is_zero and c.is_zero
print('both primitive identities zero in Q[w,k,b]; degrees of P, pi',S.degree(P,y),S.degree(pi,y))
print('quartic leading coefficient',S.factor(S.Poly(P,y).nth(4)),'constant',S.Poly(P,y).nth(0))
for j in range(4):
 A=(T+v)/6;lam=-2*A-2*v/3;C=q(j,4-j)*T-v
 assert S.expand((q(1,j+2)-q(1,6))*C-A-lam/(j+2))==0
z=S.symbols('z0:4');assert S.expand(3*sum(z)**2-8*sum(x*w for x,w in combinations(z,2))-sum((x-w)**2 for x,w in combinations(z,2)))==0
assert 3*(30*l)**2-8*360*l*l==-180*l*l
print('all four recurrence identities and strict real-variance obstruction checked')
