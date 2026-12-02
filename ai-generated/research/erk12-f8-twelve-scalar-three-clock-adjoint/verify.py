"""Genuine moved first-eight moment projection, with exact denominator clearing."""
from sympy import Poly, cancel, diff, expand, integrate, jacobi, symbols
t,h,k=symbols('t h k')
J=-1+20*t-120*t**2+300*t**3-330*t**4+132*t**5
assert expand(jacobi(5,1,1,2*t-1)/6)==J
Q=(1-t)*J
Q1=diff(Q,t)
assert Q.subs(t,0)==-1 and Q.subs(t,1)==0
assert Q1.subs(t,0)==21 and Q1.subs(t,1)==-1
assert all(integrate(Q*t**j,(t,0,1))==0 for j in range(1,6))
G=t*(t-1)*(t-h)*(t-k)
nodes=[0,1,h,k]
der=[diff(G,t).subs(t,x)for x in nodes]
den=(h*k*(h-1)*(k-1)*(h-k))**2
P=(21*(h-1)**2*(k-1)**2*(h-k)**2-h*h*k*k*(h-k)**2+
   Q1.subs(t,h)*k*k*(k-1)**2+Q1.subs(t,k)*h*h*(h-1)**2)
assert cancel(P-den*sum(Q1.subs(t,x)/q**2 for x,q in zip(nodes,der)))==0
p=Poly(P,h,k)
assert p.total_degree()==9 and not p.is_zero
assert expand(P-P.subs({h:k,k:h},simultaneous=True))==0
print('true Jacobi5 normalization, five j=1..5 moments, both endpoint derivative values')
print('exact distinct-clock denominator square and symmetric degree-nine three-clock numerator')
