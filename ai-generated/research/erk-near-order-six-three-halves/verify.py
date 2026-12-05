#!/usr/bin/env python3
"""Exact symbolic replay of fifth-stage identity, masks, moment factors, and last-node recovery."""
import sympy as S
from fractions import Fraction as F
from functools import cache
from math import prod
u,v,k,w,x=S.symbols('u v k w x')
A=S.zeros(6,6)
for i,c in enumerate((0,u,v,k,w,x)):
 if i:
  for j in range(1,i):A[i,j]=S.symbols(f'a{i+1}{j+1}')
  A[i,0]=c-sum(A[i,j]for j in range(1,i))
c=A*S.ones(6,1);C=S.diag(*c);b=S.Matrix([[*S.symbols('b1:7')]])
d=A*c;e=A*d;beta=720*b*A
B=beta[4]*A[4,3];X=(beta*A)[2];z=A[3,2];D=d[2];E=d[3]
chi=(beta*A**2*d)[0];mu=(beta*A*d)[0];T=(beta*C*A*d)[0]
def eq(p,q=0):assert S.cancel(p-q)==0
powc=lambda j:c.applyfunc(lambda q:q**j)
eq(chi,B*z*D)
eq(mu,X*D+B*E)
eq(X,beta[3]*z+beta[4]*A[4,2])
eq(beta[4]*(d[4]-A[4,1]*u),X*v+B*k-beta[3]*z*v)
eq((beta*A*powc(3))[0]-(u+v)*(beta*A*powc(2))[0]+u*v*(beta*A*c)[0],B*k*(k-u)*(k-v))
eq((beta*A*C*d)[0]-v*mu,B*E*(k-v))
eq(B*(T-w*mu),(k-w)*beta[3]*chi)
# New row-five relation, algebraic check using the support constraints.
a,chi,B,X,U,b4,b5=S.symbols('a chi B X U beta4 beta5',nonzero=True)
D=v*(v-u)/a;E=(k*(k-u)-6*U/B)/a;z=chi/(B*D)
mu=X*D+B*E
eq((v-u)*(X*v+B*k-b4*z*v),a*mu+6*U-B*k*(k-v)-a*chi*b4/B)
print('Arbitrary triangular support + fifth-stage identity pass.')

q1=(beta*C**2*(C-v*S.eye(6))*(C-k*S.eye(6))*S.ones(6,1))[0]
q2=(beta*(C-v*S.eye(6))*(C-k*S.eye(6))*d)[0]
eq(q1,beta[1]*u**2*(u-v)*(u-k)+beta[4]*w**2*(w-v)*(w-k))
eq(q2,beta[4]*d[4]*(w-v)*(w-k))
f=lambda s:s*(s-v)*(s-k)
for j in range(3):
 eq((b*C*(C-v*S.eye(6))*(C-k*S.eye(6))*powc(j))[0],
    b[1]*f(u)*u**j+b[4]*f(w)*w**j+b[5]*f(x)*x**j)
eq(beta[4],720*b[5]*A[5,4])
eq((beta*C*(C-v*S.eye(6))*(C-k*S.eye(6))*(C-w*S.eye(6))*S.ones(6,1))[0],beta[1]*u*(u-v)*(u-k)*(u-w))
print('Effective and original-weight polynomial masks pass.')

@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*prod(map(fac,t))
bullet=();chain2=(bullet,);chain3=(chain2,);chain4=(chain3,);chain5=(chain4,);chain6=(chain5,)
# b A^j d, c mixes, or bush vectors. Adding leaves corresponds to C.
assert fac(chain6)==720
assert 720//fac((chain4,))==6 # chain5
assert 720//fac((chain3,bullet))==24 # C*chain4? order5 factorial30
assert 720//fac(((chain2,bullet),))==18 # A C d
assert 720//fac(((chain2,bullet,bullet),))==12 # A C² d
assert 720//fac((chain3,))==30 # A d
assert 720//fac(((chain3,bullet),))==4 # A C A d
for j,n in ((4,24),(3,36),(2,60)):
 assert 720//fac((tuple(bullet for _ in range(j)),))==n
# Positive two-node moment matrix, recovery after the fifth clock vanishes.
assert F(1,4)*F(1,6)-F(1,5)**2==F(1,600)
x0=F(1,6)/F(1,5);g6=F(1,5)/x0;b60=g6/x0**3
assert (x0,g6,b60)==(F(5,6),F(6,25),F(1296,3125))
assert F(1,4)-g6==F(1,100)
# The final powers for the cap argument.
assert 1-F(3,2)==-F(1,2) and (1-F(3,2))/2==-F(1,4)
assert 1-F(3,2)+2*(-F(1,4))-4*(-F(1,4))==0
assert F(7,5)*F(5,2)==F(7,2)
print('Moment targets, positive determinant, node/weight recovery and exponent arithmetic pass.')
