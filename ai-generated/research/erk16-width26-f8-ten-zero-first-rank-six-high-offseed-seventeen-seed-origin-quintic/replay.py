#!/usr/bin/env python3
"""Characteristic-zero projection for the literal seed-origin quintic slice."""
import sympy as s
from flint import fmpq,fmpq_mpoly_ctx
a,b,u,X,T=s.symbols('a b u X T')
Q=T**4+u*T**3-(12*u+15)*T**2/7+(6*u+10)*T/7-4*u/35-s.Rational(3,14)
assert all(s.integrate(T**j*Q,(T,0,1))==0 for j in (1,2,3))
J4=s.expand(a**4*Q.subs(T,X/a))
r=[]
for j in (0,1):
    c=s.Poly(s.expand(X*J4),X)
    r.append(s.Poly(s.cancel(sum(cf*((1-b**(k+j+1))/(k+j+1)-(1-b**(k+j+2))/(k+j+2)) for (k,),cf in c.terms())/(b-1)**2),u))
R=fmpq_mpoly_ctx.get(('a','b'))
A,B=R.gens(); Z=R.constant(0); O=R.constant(1)
def cv(x):return R.from_dict({I:fmpq(str(c)) for I,c in s.Poly(x,a,b,domain=s.QQ).terms()})
L=[cv(t.nth(1)) for t in r]; M=[cv(t.nth(0)) for t in r]
def nonzero_remove(g,*guards):
    assert g
    for q in guards:
        assert q
        while g%q==0:g//=q
    return g
N=nonzero_remove(L[0]*M[1]-L[1]*M[0],A,B-1)
assert N.degrees()==(6,8)
def det3(X,Y,W):
  return X[0]*(Y[1]*W[2]-Y[2]*W[1])-X[1]*(Y[0]*W[2]-Y[2]*W[0])+X[2]*(Y[0]*W[1]-Y[1]*W[0])
def build(i):
  F=[Z]*5
  for k in range(5):
    c=J4.coeff(X,k)
    F[k]=L[i]*cv(c.subs(u,0))-M[i]*cv(c.coeff(u))
  assert F[4]==L[i]
  P=[Z]*7
  for k,x in enumerate(F):
    for j,y in enumerate((A*B,-A-B,O)):P[k+j]+=x*y
  C=[[sum(q/((i+j+k+2)*(i+j+k+3)) for k,q in enumerate(P)) for j in range(3)] for i in range(6)]
  U=[nonzero_remove(det3(*(C[j] for j in I)),A,B-1) for I in [(0,1,2),(0,1,3)]]
  return C,U

def associates(f,g):
    assert f and g and f%g==0 and (f//g).degrees()==(0,0)

P=[]
for i in (0,1):
    _,U=build(i)
    poly=[N.resultant(q,'b') for q in U]
    deg=[r.degrees()[0] for r in poly]
    assert tuple(deg)==[(200,201),(215,216)][i]
    g=poly[0].gcd(poly[1])
    v=0
    while g%(A-1)==0:
        g//=A-1
        v+=1
    assert (v,g.degrees()[0])==[(24,33),(30,42)][i]
    P.append(g*(A-1)**v)
    print(f"row {i}: exact projection degrees {deg}; (a-1) multiplicity {v}")
associates(P[0].gcd(P[1]),(A-1)**24)
print("joint projection gcd is associated to (a-1)^24")
print("literal seed-origin no-earlier-unit v=2 moving chart excluded")
