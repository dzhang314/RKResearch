#!/usr/bin/env python3
"""An exact scaled-head deformation and its grade-five rank-one obstruction."""
import sympy as S
from functools import lru_cache
r=S.Rational
u,v,w,q,X,b,x=S.symbols('u v w q X b x')
# The degree-three head's target value q for every normalized degree-four
# rooted weight forces this last old clock on the generic nonzero path.
eq=(u-2*q)*(q/2-w/6)+q*(q-(u+w)/3+u*w/2)
assert S.factor(eq-u*(3*w*q-w+q)/6)==0

A=S.Matrix([[0,0,0,0,0],[r(1,6),0,0,0,0],[-r(22,21),r(12,7),0,0,0],
            [r(7,16),-r(1,12),r(7,48),0,0],[r(13,20),-r(4,5),r(7,20),r(4,5),0]])
e=S.eye(5)
D=e[0,:]+X*(6*A[4,:]-4*e[0,:]-2*e[4,:])+X**2*(3*e[4,:]+3*e[0,:]-6*A[4,:])
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
 if k==1:return [()]
 V=[t for j in range(1,k)for t in trees(j)]
 def walk(i,r):
    if r==0:yield ()
    for j in range(i,len(V)):
      t=V[j];z=n(t)
      if z>r:break
      for parts in walk(j,r-z):yield (t,)+parts
 return list(walk(0,k-1))
@lru_cache(None)
def F(t):
 y=S.ones(5,1)
 for v in t:y=y.multiply_elementwise(n(v)*A*F(v))
 return y
for j in range(1,4):
 for t in trees(j):assert S.factor((D*F(t))[0]-X**(j-1))==0
for t in trees(4):
 assert(A[4,:]*F(t))[0]==r(1,5)
 assert S.factor((X**3-(D*F(t))[0]).subs(X,1-u)+u*(u-1)*(u-r(1,5)))==0
H=[]
for j in range(4,6):
 for t in trees(j):
   if any(n(v)>3 for v in t):continue
   h=S.expand(X**(j-1)-(D*F(t))[0])
   assert h.subs(X,0)==h.subs(X,1)==0
   H.append([S.Poly(h,X).nth(k)for k in range(5)])
assert S.Matrix(H).rank()==3
# The old endpoint of an actual size-four unary extension is now 4q,
# not one. Its degree-five primitive error includes nonzero affine input.
for t in trees(4):
 assert F((t,))[4]==r(4,5)
# Eliminate the actual first two normalized rough/contact taps on KP2.
K=lambda z:z*(z-1)
J=lambda f,z:S.integrate(f,(u,z,1))
s0=[K(u)*u**j for j in range(3)]
det=S.det(S.Matrix([[J(h,b),h.subs(u,b),J(h,x)]for h in s0]))
assert S.factor(det-b*(x-b)**2*(b-1)**4*(x-1)**2*(2*b*x+b+2*x)/120)==0
Q=lambda z:K(z)**2
dq=lambda z:2*K(z)*(2*z-1)
f=1-u
res=-(x-b)*Q(x)/Q(b)*f.subs(u,b)-J(f,x)+J(f,b)*Q(x)*(1-(x-b)*dq(b)/Q(b))/Q(b)
assert S.factor(res.subs(x,-b/(2+2*b))+b*(2*b+3)**2*(3*b+2)**2/(32*(b+1)**5))==0
print("Exact different scaled head; the affine defect cannot stay on the old scored rank-one line.")
