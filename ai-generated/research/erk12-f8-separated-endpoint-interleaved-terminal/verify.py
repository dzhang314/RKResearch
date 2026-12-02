"""Exact new rational forward specialization; no numerical root is used."""
from hashlib import sha256
from math import prod
from sympy import QQ, Rational as Q, Poly, gcd, integrate, symbols
X,r=symbols("X r")
x,y=Q("0.399014362844"),Q("0.184406200811")
O=Q(1)
m=[O,y**3*(6*y*y-15*x*y+10*x*x)/x**5,
   (30*x*x*y-20*x*x-60*x*y+45*x+30*y-24)/x**5]
v=[x,y,O]
w=[1/(b*prod(a-c for j,c in enumerate(v)if i!=j))for i,(a,b)in enumerate(zip(v,m))]
J=lambda x:-1+20*x-120*x*x+300*x**3-330*x**4+132*x**5
Xi=sum(a*J(1-a)*b for a,b in zip(v,w))
assert Xi
M=prod(X-a for a in v)
S=[]
for i in (1,2):
    h=X**i*M
    assert all(h.subs(X,a)==0 for a in v)
    I=integrate(h,(X,0,r))
    L=sum(b*I.subs(r,a)for a,b in zip(v,w))
    f=Poly(r*J(1-r)*L-I*Xi,r,domain=QQ)
    assert f.degree()==6
    N=f.clear_denoms()[1].primitive()[1]
    print("Original fixed forward probe",i,"degree",f.degree(),
          "primitive numerator coefficient digest",sha256(','.join(map(str,N.all_coeffs())).encode()).hexdigest())
    S.append(f)
assert gcd(*S).as_expr()==r
print("Exactly gcd r; all guarded real scalar tail clocks excluded at full fifth rank")
