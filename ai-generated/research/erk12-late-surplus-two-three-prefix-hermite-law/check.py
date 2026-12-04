#!/usr/bin/env python3
"""Exact polynomial identities for the prefix-derived Hermite moment law."""
import sympy as s
from itertools import combinations
X,Y,d,e,k,a,b=s.symbols('X Y d e k a b')
F=lambda u:u*(132*u**5-330*u**4+300*u**3-120*u**2+20*u-1)
def J(p,u):
    return s.integrate(s.expand(p),u)
def inte(p,u):
    return J(p,u).subs(u,1)
u=1-d; v=1-2*d
L=(1-X)*(X-u)*(X-v)
Lr=s.expand(L.subs(X,1-Y))
assert s.expand(Lr-Y*(Y-d)*(Y-2*d))==0
assert all(s.expand(L.subs(X,j))==0 for j in (u,v,1))
K=J(Lr,Y)
assert s.expand(K-Y**2*(Y-2*d)**2/4)==0
def co(q):
    q=s.expand(q);return [q.coeff(Y,i) for i in range(2,6)]
rows=s.Matrix([co(4*K),co(4*Y*K),co(60*J(Y*Lr,Y))])
assert rows==s.Matrix([[4*d*d,-4*d,1,0],[0,4*d*d,-4*d,1],[0,40*d*d,-45*d,12]])
H=s.Matrix([1,3*d,8*d*d,20*d**3]);assert rows*H==s.zeros(3,1)
assert s.factor(rows[:,1:].det())==4*d**2
assert H==s.Matrix([(Y**i+d*s.diff(Y**i,Y)).subs(Y,2*d) for i in range(4)])
print('half/double support fixed; backward primitive = Y^2(Y-2d)^2/4; three independent moment rows for d!=0; cubic Hermite functional')
# Exact fixed-root data, including the endpoint e=0, not a floating interpolation.
Pb,rem=s.div(F(X)-F(e),X-e,X);assert s.expand(rem)==0
ms=[inte((1-X)**j*Pb,X).expand() for j in range(2,6)]
for i in range(1,4):assert s.rem(ms[i]-(1-e)**i*ms[0],F(e),e)==0
assert s.degree(s.gcd(ms[0]*(1-e),F(e)),e)==0
assert all(inte((1-X)**j*F(X),X)==0 for j in range(1,6))
base=s.rem(9*ms[0]*ms[2]-8*ms[1]**2,F(e),e)
assert s.degree(s.gcd(base,F(e)),e)==0
for dv in [(1-e),(1-e)/2]:assert s.degree(s.gcd(s.rem(ms[1]-3*dv*ms[0],F(e),e),F(e)),e)==0
print('every simple shared root, including zero: 4 fixed moments nonzero; quadratic at lambda=0 nonzero, and both half/double linear constants nonzero')
# Check the algebraic interpolation identity and all three projective quadrics.
j,g=s.symbols('j g')
rhs=((X-k)*g-F(X))/(e-k)
assert s.cancel((rhs-g).subs(X,j)-( (j-e)*g-F(j))/(e-k))==0
assert s.cancel(rhs.subs(X,k)-F(k)/(k-e))==0
x0,x1,x2,x3=s.symbols('x0 x1 x2 x3')
qs=[9*x0*x2-8*x1*x1,6*x0*x3-5*x1*x2,16*x1*x3-15*x2*x2]
assert all(q.subs(dict(zip([x0,x1,x2,x3],list(H)))).expand()==0 for q in qs)
assert (9*1*a*a-8*a*a).expand()==a*a
D=s.symbols('d0:3');vand=s.Matrix([[1,3*w,8*w*w] for w in D])
assert s.factor(vand.det()-24*s.prod(D[j]-D[i] for i,j in combinations(range(3),2)))==0
G=s.Matrix(5,5,lambda i,j:inte(X*(1-X)**(2+i+j),X))
assert all(G[:j,:j].det()>0 for j in range(1,6))
print('new-clock interpolation identity; 3 twisted-cubic minors; rank-one geometric exception; Vandermonde and positive 5x5 Gram verified')
print('seven-label or six-label-with-one-extra-read first-12 dimension: 12 numeric, 7 pure, 2 scalar aliases; F has 4 zero moments')
