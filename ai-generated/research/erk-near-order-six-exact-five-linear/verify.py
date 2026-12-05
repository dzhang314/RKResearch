#!/usr/bin/env python3
"""Exact compact replay of D(1) rigidity near the order-six chain target."""
from fractions import Fraction as F
from functools import cache
from math import prod
import sympy as S

# Arbitrary triangular support, with all rows but the first free.
u,v,k,w,x,a,U,chi=S.symbols('u v k w x a U chi')
A=S.zeros(6,6)
for i,c in enumerate([0,u,v,k,w,x]):
 if i:
  for j in range(1,i):A[i,j]=S.symbols(f'a{i+1}{j+1}')
  A[i,0]=c-sum(A[i,j]for j in range(1,i))
one=S.ones(6,1);c=A*one;d=A*c;e=A*d;C=S.diag(*c);b=S.Matrix([[*S.symbols('b1:7')]])
beta=720*b*A;B=beta[4]*A[4,3];z=A[3,2];D=d[2]
eq=lambda p,q=0:assert_equal(p,q)
def assert_equal(p,q=0):assert S.cancel(p-q)==0
eq((beta*A**2*d)[0],B*z*D)
eq(B*e[3],B*z*D);eq(D,A[2,1]*u)
p3,p4,p5,p6=S.symbols('p3 p4 p5 p6');P=S.Matrix([0,0,p3,p4,p5,p6])
eq((beta*A**2*P)[0],B*z*p3)
eq((beta*A*P.subs(p3,0))[0],B*p4)
eq((A*P.subs(p3,0))[3],0)
assert all(e[i]==0 for i in range(3))
eq(S.Matrix.hstack(one,c,d)[:3,:].det(),u*D)
print('Universal triangular support, head pivots and chain factorization pass.')

# Pairing matrix from exact lower-order moments, with u,U arbitrary.
R=S.Rational
Uexpr=2-5*u-a
m=[
 chi,6*U,0,
 R(1,24),(U+2*u)/6,(U+u)/24,
 R(1,30),(3*U+7*u)/24,(4*U+5*u)/120
]
H=S.Matrix(3,3,m)
for lhs,rhs in [
 (R(1,3)-u/2-a/6,H[1,1]),
 (R(1,12)-u/6-a/24,H[1,2]),
 (R(1,4)-u/3-a/8,H[2,1]),
 (R(1,15)-u/8-a/30,H[2,2]),
 (720*(R(1,60)-u/24-a/120),6*U),
]:eq(lhs,rhs.subs(U,Uexpr))
det=(chi*U**2+(2*chi-6)*U*u+5*chi*u**2)/2880
eq(H.det(),det)
Q=S.Matrix([[chi,chi-3],[chi-3,5*chi]])
eq((S.Matrix([[U,u]])*Q*S.Matrix([U,u]))[0],2880*det)
eq(Q.det(),4*chi**2+6*chi-9)
chi0=3*(S.sqrt(5)-1)/4
eq(Q.det().subs(chi,chi0))
assert S.ask(S.Q.positive(chi0)) and S.ask(S.Q.positive(1-chi0))
eq(Q.det(),4*(chi-chi0)*(chi+3*(S.sqrt(5)+1)/4))
eq(det.subs(chi,1),((U-2*u)**2+u**2)/2880)
print('Exact pairing determinant and positive-definiteness threshold pass.')

@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*prod(map(fac,t))
@cache
def trees(n):
 if n==1:return ((),)
 all0=[t for j in range(1,n)for t in trees(j)]
 def part(r,start):
  if not r:yield ();return
  for i in range(start,len(all0)):
   t=all0[i];q=size(t)
   if q<=r:
    for ts in part(r-q,i):yield (t,)+ts
 return tuple(part(n-1,0))
nchecked=0
for n in range(1,5):
 for t in trees(n):
  extended=(t,);leaf=t+((),)
  assert fac(extended)==(n+1)*fac(t)
  assert fac(leaf)*n==(n+1)*fac(t)
  assert F(1,fac(extended))-F(1,fac(t))+F(1,fac(leaf))==0
  nchecked+=1
assert nchecked==8
print('All eight order<=4 tree annihilation identities pass.')

# Non-D(1) exact fifth-order example, Fehlberg's six-stage pair.
A=[[],[F(1,4)],[F(3,32),F(9,32)],
 [F(1932,2197),F(-7200,2197),F(7296,2197)],
 [F(439,216),F(-8),F(3680,513),F(-845,4104)],
 [F(-8,27),F(2),F(-3544,2565),F(1859,4104),F(-11,40)]]
b=[F(16,135),F(0),F(6656,12825),F(28561,56430),F(-9,50),F(2,55)]
ax=lambda q:[sum(a*x for a,x in zip(row,q)) for row in A]
dot=lambda b,q:sum(bj*qj for bj,qj in zip(b,q))
@cache
def phi(t):return [prod(q) for q in zip(*(ax(phi(s))for s in t))] if t else [F(1)]*6
c=ax([F(1)]*6)
r=[sum(b[i]*A[i][j]for i in range(j+1,6))-b[j]*(1-c[j])for j in range(6)]
assert r[-1]==F(-1,55) # D(1) fails.
for n in range(1,6):
 for t in trees(n):assert fac(t)*dot(b,phi(t))==1
 for t in trees(n):
  if n<=4:assert dot(r,phi(t))==0
T=()
for i in range(5):T=(T,)
assert fac(T)==720 and 720*dot(b,phi(T))==F(9,26)
assert F(9,26)<F(9,10) and S.Rational(9,10)<chi0
Q= S.Matrix([[S.Rational(x.numerator,x.denominator) for x in phi(t)]for n in range(1,5)for t in trees(n)])
assert Q.rank()<=5
print('Fehlberg example: all seventeen exact lower conditions; D(1) fails; chain-six weight 9/26; weight-vector rank',Q.rank())
