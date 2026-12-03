"""Exact polynomial identities for a real five-site primal/dual obstruction."""
import sympy as s
n,a,b,k,v,x=s.symbols("n a b k v x")
U,W,Z=s.symbols("D_j D_j1 D_j2")
div=s.expand
rel0=(n*k-1)*W-n*k*v*U
rel1=((n+1)*k-1)*Z-(n+1)*k*v*W
d=n*a*U+(1+n*b-(n+1)*a)*W-(n+1)*b*Z
E=(a*(n*k-1)+(1+n*b-(n+1)*a)*k*v)*((n+1)*k-1)-(n+1)**2*b*k**2*v**2
# Clear the two consecutive recurrences, permitting ((n+1)k-1)=0.
assert div(k*v*((n+1)*k-1)*d - E*W + a*((n+1)*k-1)*rel0+(n+1)*b*k*v*rel1)==0
assert s.degree(E,n)<=2 and s.factor(E.subs(n,1/k-1)+b*v**2)==0
print("Two consecutive literal moment recurrences give D_(j+1) E(j+1)=0; E is quadratic and E(1/k-1)=-bv^2.")
q0=(x-1)/5;q1=q0+(x-1)*(x-v)/4
q2=(x-1)*(x*x/3+(3-5*v)*x/12+s.Rational(1,5)-v/4+v*v/12)
assert s.expand(q2).coeff(x,3)==s.Rational(1,3)
assert s.factor(s.expand(q2).coeff(x,2)+(1+5*v)/12)==0
assert q2.subs(x,1)==0 and s.factor((q2-q0).subs(x,v))==0
assert s.factor(q2-(1+v)*q1+v*q0-(x-1)*(x-v)**2/3)==0
print("In the last nonsingular measure case Q2-(1+v)Q1+v Q0=(X-1)(X-v)^2/3, contradicting the third distinct donor.")
