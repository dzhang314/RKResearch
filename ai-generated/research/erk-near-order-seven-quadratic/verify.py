#!/usr/bin/env python3
"""Exact algebra replay for order-seven quadratic obstruction."""
from math import prod
import sympy as S
R=S.Rational
leaf=()
def ext(t,n=1):
    for _ in range(n):t=(t,)
    return t
def addleaves(t,q):return t+(leaf,)*q
def order(t):return 1+sum(map(order,t))
def fac(t):return order(t)*prod(map(fac,t))
d=ext(leaf,2);V=ext(d,2);W=ext(V)
assert (order(V),fac(V))==(5,120)
assert (order(W),fac(W))==(6,720)
for q in range(3):
    assert R(24,fac(addleaves(V,q)))==R(1,5+q)
assert fac(addleaves(W,1))==840
Ac2=ext((leaf,leaf))
assert order(Ac2+Ac2)==7 and fac(Ac2+Ac2)==63
print('All chain/leaf defect and square-moment tree factorials pass.')

H=S.Matrix(3,3,lambda i,j:R(1,3+i+j))
mins=[H[:k,:k].det()for k in (1,2,3)]
assert all(z>0 for z in mins)
print('Exact shifted moment matrix leading principal minors:',*[str(z)for z in mins])
w,x,y,b5,b6,b7=S.symbols('w x y b5 b6 b7')
m=lambda n:b5*w**n+b6*x**n+b7*y**n
HH=S.Matrix(3,3,lambda i,j:m(2+i+j))
Vand=S.Matrix([[1,1,1],[w,x,y],[w*w,x*x,y*y]])
mu=S.diag(b5*w*w,b6*x*x,b7*y*y)
assert all(S.expand(z)==0 for z in HH-Vand*mu*Vand.T)
f=S.Matrix([x*y,-x-y,1]);fw=(w-x)*(w-y)
assert S.expand((f.T*HH*f)[0]-b5*w*w*fw*fw)==0
print('Hankel congruence and exact isolated polynomial-square identity pass.')

m2=lambda n:b6*x**n+b7*y**n
for n in (3,4):
    assert S.expand(m2(n+2)-(x+y)*m2(n+1)+x*y*m2(n))==0
assert S.expand(m2(3)*m2(5)-m2(4)**2-b6*b7*x**3*y**3*(x-y)**2)==0
K=S.Matrix([[R(1,5),-R(1,4)],[R(1,6),-R(1,5)]])
assert K.det()==R(1,600)
e1,e2=K.inv()*S.Matrix([R(1,6),R(1,7)])
assert (e1,e2)==(R(10,7),R(10,21))
assert e1*e1-4*e2==R(20,147)
print('Two-surviving-node recurrence and limit discriminant pass.')

# Independent symbolic full tableau support and first-four Ac² values.
A=S.zeros(7)
for i in range(7):
    for j in range(i):A[i,j]=S.Symbol(f'a{i+1}{j+1}')
c=A*S.ones(7,1);d0=A*c;V0=A*A*d0;W0=A*V0
uu,vv,kk,ww=c[1:5];D=d0[2];E=d0[3];z=A[3,2]
assert all(S.expand(q)==0 for q in V0[:4])
assert S.expand(V0[4]-A[4,3]*z*D)==0
assert all(S.expand(q)==0 for q in W0[:5])
assert S.expand(W0[5]-A[5,4]*V0[4])==0
q0=A*c.applyfunc(lambda q:q*q)
assert q0[0]==0 and q0[1]==0
assert S.expand(q0[2]-uu*D)==0
assert S.expand(q0[3]-uu*E-z*vv*(vv-uu))==0
assert S.expand(q0[5]-A[5,4]*ww**2-sum(A[5,i]*c[i]**2 for i in range(4)))==0
print('All full-tableau chain and square-vector support identities pass.')

# Replay non-generic signed rational clock examples in the masked algebra.
for example in [
    (R(1,7),R(1,7),R(4,3),R(1,5),R(-4,5),R(2,3)),
    (R(0),R(3,5),R(-4,7),R(1,2),R(-1,7),R(1,4)),
    (R(1,10),R(100),R(101),R(3,4),R(1,100),R(2,77)),
    (R(1,10000),R(1,3),R(4,5),R(8,7),R(2,3),R(7,8)),
]:
    sub=dict(zip((w,x,y,b5,b6,b7),example))
    H1=HH.subs(sub);ff=f.subs(sub)
    assert (ff.T*H1*ff)[0]==(b5*w*w*fw*fw).subs(sub)
print('Masked moment algebra passes signed, repeated, zero and large-node examples.')
