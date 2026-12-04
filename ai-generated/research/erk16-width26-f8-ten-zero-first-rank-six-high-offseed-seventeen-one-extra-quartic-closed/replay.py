#!/usr/bin/env python3
"""Exact right-only quartic elimination for the one-extra invisible base."""
import sympy as s
from itertools import combinations
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx
b,t,X,T=s.symbols('b t X T'); y=1-b
Q=T**4+t*T**3-(12*t+15)*T**2/7+(6*t+10)*T/7-4*t/35-s.Rational(3,14)
assert all(s.integrate(T**j*Q,(T,0,1))==0 for j in (1,2,3))
J=s.expand(s.cancel(y**4*Q.subs(T,(1-X)/y)))
C=fmpq_mpoly_ctx.get(('b','t'));B,T0=C.gens(); one=C.constant(1);zero=C.constant(0)
def cv(P):return C.from_dict({I:fmpq(str(c)) for I,c in s.Poly(P,b,t,domain=s.QQ).terms()})
A=[cv(J.coeff(X,j)) for j in range(5)]
def det(M):
  T=[row[:] for row in M];n=len(T);prev=one;sign=1
  for k in range(n-1):
    i=next((i for i in range(k,n) if T[i][k]),None)
    if i is None:return zero
    if i!=k:T[k],T[i]=T[i],T[k];sign=-sign
    d=T[k][k]
    for i in range(k+1,n):
      for j in range(k+1,n):
        z=d*T[i][j]-T[i][k]*T[k][j]
        assert z%prev==0
        T[i][j]=z//prev
      T[i][k]=zero
    prev=d
  return sign*T[-1][-1]
def matrix(A,w):
  B0=[-B*A[0]]+[A[j-1]-B*A[j] for j in range(1,len(A))]+[A[-1]]
  return [[sum(z/((i+j+k+2)*(i+j+k+3)) for k,z in enumerate(B0))
             for j in range(w)] for i in range(6)]
def strip(M,*X):
  assert M
  for x in X:
    while M%x==0:M//=x
  return M
M=matrix(A,4)
rows=[[M[i] for i in I] for I in combinations(range(6),4)]
md=[strip(det(M),B-1) for M in rows]

assert len(md)==15 and all(P.degrees()==(20,4) for P in md)
R=[md[0].resultant(md[k],"t") for k in (1,2,3)]
assert all(P.degrees()==(144,0) for P in R)
G=R[0].gcd(R[1]).gcd(R[2])
assert G%(B-1)**16==0 and (G//(B-1)**16).degrees()==(0,0)
print("unanchored: three degree-144 projections; exact gcd (b-1)^16")

j0=J.coeff(X,0)
D=cv(j0.coeff(t))
E=cv(j0.subs(t,0))
assert D.gcd(E).degrees()==(0,0)
DD=[D*cv(J.coeff(X,i).subs(t,0))-E*cv(J.coeff(X,i).coeff(t)) for i in range(1,5)]
assert DD[-1]==D
L=matrix(DD,5)
ml=[strip(det([L[i] for i in I]),B-1,D) for I in combinations(range(6),5)]
assert len(ml)==6 and all(P.degrees()==(35,0) for P in ml)
G=ml[0]
for q in ml[1:]:G=G.gcd(q)
assert G.degrees()==(0,0)
print("anchored: verified pivot guard; six degree-35 minors have gcd 1")
