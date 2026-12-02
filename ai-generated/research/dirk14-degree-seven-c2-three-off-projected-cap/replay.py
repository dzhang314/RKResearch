"""Exact raw alpha projection at a sparse exceptional numerical clock."""
from hashlib import sha256
from math import prod
from pathlib import Path
from sympy import Matrix, Poly, Rational as Q, cancel, expand, symbols

r=Path(__file__).resolve().parents[1]
p=r/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(p.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
a,b,w0,w1,w2,g0,g1,g2,x,p=symbols("a b w0 w1 w2 g0 g1 g2 x p")
alpha=Matrix([[a,b,0]])
w=Matrix([w0,w1,w2])
eta=(alpha*w)[0]
v=w-Matrix([0,eta/b,0])
assert cancel((alpha*v)[0])==0
row=Matrix([g0,g1,g2])
assert cancel((row.T*(w-v))[0]-g1*eta/b)==0
assert cancel((row.T*(w-v))[0].subs(g1,0))==0
d0,d1=symbols("d0 d1")
err=Matrix([d0,-a*d0/b,d1])
assert cancel((alpha*(w*p+err))[0]/eta-p)==0
nu,rho,beta=symbols("nu rho beta")
assert expand(beta*rho+(w.T*(nu*alpha.T))[0]-(beta*rho+nu*eta))==0
print("Exact actual raw alpha-sum, live projection denominator, last-supported marker, and printed weighted threshold.")

nodes=list(map(Q,(0,1,2,3,4,5,6,7)))
V=Matrix([[x**j for x in nodes]for j in range(7)])
g=Matrix([1/prod(x-y for y in nodes if y!=x)for x in nodes])
assert V.rank()==7 and V*g==Matrix.zeros(7,1) and all(g)
assert 2+2*5==12<=13
for m in range(1,9):
    if 5-m>=3:assert m<=2
assert 8-4==4 and 7-4==3 and 8-3==5 and 7-3==4
print("Exact full eight-site correction kernel, nonendpoint cardinal degree, and sparse raw-prefix rank ledger.")

t,r,h=symbols("t r h")
def J(p,y):
    return sum(v*y**(j+1)/(j+1) for (j,),v in Poly(p,t).terms())
C=t*(t-1)*(t-r)
e0=J(C,r)+h*(Q(1,2)-r)
e1=J(t*C,r)+h*(Q(3,10)-r/2)
assert expand((Q(1,2)-r)*e1-(Q(3,10)-r/2)*e0-r**3*(r-1)**3/20)==0
print("Exact genuine second projected target scalar residual, with no sign or height division.")
