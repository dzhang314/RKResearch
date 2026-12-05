#!/usr/bin/env python3
"""Exact support algebra, integrals, and independent non-C2 rational D1 witnesses."""
from fractions import Fraction as F
from functools import cache
from math import prod
import sympy as S

u,v,k,w,t=S.symbols('u v k w t')
a32,a42,a43,a52,a53,a54,a62,a63,a64,a65=S.symbols('a32 a42 a43 a52 a53 a54 a62 a63 a64 a65')
b1,b2,b3,b4,b5,b6=S.symbols('b1 b2 b3 b4 b5 b6')
A=S.Matrix([
 [0,0,0,0,0,0],[u,0,0,0,0,0],[v-a32,a32,0,0,0,0],
 [k-a42-a43,a42,a43,0,0,0],
 [w-a52-a53-a54,a52,a53,a54,0,0],
 [1-a62-a63-a64-a65,a62,a63,a64,a65,0],
])
b=S.Matrix([[b1,b2,b3,b4,b5,b6]])
one=S.ones(6,1);c=A*one;C=S.diag(*c);I=S.eye(6);d=A*c;e=A*d
beta=720*b*A;B=beta[4]*a54;D=d[2];E=d[3];Y=B/720
scalar=lambda x:x[0,0]
mom=lambda q:scalar(b*q)
power=lambda n:c.applyfunc(lambda x:x**n)
eq=lambda p,q=0:assert_eq(p,q)
def assert_eq(p,q=0):
 assert S.expand(p-q)==0
f=lambda t:t*(t-u)*(t-v)
fC=C*(C-u*I)*(C-v*I)
N4=mom(fC*(C-w*I)*(C-I)*one);N5=mom(fC*(C-k*I)*(C-I)*one)
theta=mom(A**3*d);chi=scalar(beta*A**2*d);mu=scalar(beta*A*d)
eq(chi,B*a43*D);eq(theta,Y*e[3]);eq((b*A**2)[3],Y)
eq(scalar(beta*A*power(3))-(u+v)*scalar(beta*A*power(2))+u*v*scalar(beta*A*c),B*f(k))
eq(scalar(beta*A*C*d)-v*mu,B*E*(k-v))
eq(B*(scalar(beta*C*A*d)-w*mu),(k-w)*beta[3]*chi)
p3,p4,p5,p6=S.symbols('p3 p4 p5 p6')
P0=S.Matrix([0,0,p3,p4,p5,p6])
eq(scalar(beta*A**2*P0),B*a43*p3)
eq(scalar(beta*A*P0.subs(p3,0)),B*p4)
eq(mom((C-w*I)*(C-I)*e)*Y*f(k),theta*N4)
eq(N4-N5,(k-w)*mom(fC*(C-I)*one))
print('Arbitrary triangular support and degree-five mask identities: exact.')

integ=lambda p:S.integrate(p,(t,0,1))
P=(1-2*u-2*v+5*u*v)/120
eq(integ(f(t)*(t-w)*(t-1))-720*P*(3*w-2)/360,-(w-1)*(5*u*v-u-v)/60)
eq(integ(f(t)*(t-k)*(t-1)).subs({u:0,k:1}),(1-2*v)/60)
# moment constants and two-node recurrence
s0,s1=S.symbols('s0 s1')
m=[s0*w**j+s1 for j in range(3)]
eq(m[2]-m[1],w*(m[1]-m[0]))
w0=(F(1,6)-F(1,5))/(F(1,5)-F(1,4));assert w0==F(2,3)
beta5=(F(1,4)-F(1,5))/((1-w0)*w0**3);beta6=F(1,4)-beta5*w0**3
assert (beta5,beta6)==(F(81,160),F(1,10))
assert [F(1,j+1)-beta5*w0**j-beta6 for j in range(1,5)]==[F(1,16),F(1,120),F(0),F(0)]
assert integ(t*(t-S.Rational(2,3))*(t-1))==S.Rational(1,36)
assert integ(t**2*(t-S.Rational(2,3))*(t-1))==S.Rational(1,180)
a,s,R,G1,G2=S.symbols('a s R G1 G2')
U=a*s-5*u
eq(s*G2-(2/a)*u*G1-12/a*R*U,(G2-12*R)*s-((2/a)*G1-60/a*R)*u)
assert [2*F(1,z)-F(1,y)for z,y in ((6,3),(8,4),(10,5))]==[0,0,0]
assert 4*F(1,20)-4*F(1,10)+F(1,5)==0
# Factor-cleared moments for unscaled support formulas.
assert [720//n for n in (720,360,120,60,24,240,180)]==[1,2,6,12,30,3,4]
print('Mask polynomial integral, two-node recovery, and square constraints: exact.')

# Independent exact rational witnesses in a regular branch of Cassity's case V.
# The rational formulas encode a subset of the D1 class; the theorem above
# does not rely on classification or genericity.
def va(u,v,k,m,chain):
 N=[-(162+126*m+27*m*m),210+180*m+45*m*m,-(300+300*m+90*m*m),500+600*m+210*m*m]
 H=[-(438+324*m+63*m*m),540+420*m+90*m*m,-(700+600*m+150*m*m),1000+1000*m+300*m*m]
 T=[n-u*h for n,h in zip(N,H)]
 w=-(T[0]+T[1]*(v+k)+T[2]*v*k)/(T[1]+T[2]*(v+k)+T[3]*v*k)
 tail=[v,k,w,F(1)];c=[F(0),u,*tail]
 h=3*m*m+12*m+10;N=[(9*m+20)/(6*h),(2*m+5)/(2*h),(3*m+8)/(4*h),3*(4*m+11)/(20*h)]
 nu=1-4*u-u*m;om=F(10,3)*u+m
 weights=[]
 for i,z in enumerate(tail):
  p=[F(1)];den=F(1)
  for j,y in enumerate(tail):
   if i!=j:
    den*=z-y;p=[r-y*q for r,q in zip([0]+p,p+[0])]
  weights.append(sum(pj*Nj for pj,Nj in zip(p,N))/den*(nu+om*z)/(z*(z-u)))
 d=[F(0),F(0),*[z*(z-u)*(1+m*z)/(2*(nu+om*z)) for z in tail]]
 b2=(F(1,2)-sum(b*z for b,z in zip(weights,tail)))/u
 b=[1-b2-sum(weights),b2,*weights];ell=[bi*(1-ci) for bi,ci in zip(b,c)]
 # Reconstruct via the two order-five moments instead of preexpanded X,Y.
 a=v*(v-u)/d[2]
 Y=(F(1,60)-u/24-a/120)/(k*(k-u)-a*d[3])
 X=(F(1,120)-Y*d[3])/d[2]
 z=chain/(720*Y*d[2])
 A=[[],[u],[v-d[2]/u,d[2]/u],[F(0)]*3,[F(0)]*4,[F(0)]*5]
 A[3][2]=z;A[4][3]=Y/ell[4];A[4][2]=(X-ell[3]*z)/ell[4]
 A[5][4]=ell[4]/b[5];A[5][3]=(ell[3]-b[4]*A[4][3])/b[5]
 A[5][2]=(ell[2]-b[3]*z-b[4]*A[4][2])/b[5]
 for i in range(3,6):
  A[i][1]=(d[i]-sum(A[i][j]*c[j]for j in range(2,i)))/u
  A[i][0]=c[i]-sum(A[i][1:])
 return A,b,c,d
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
    for x in part(r-q,i):yield (t,)+x
 return tuple(part(n-1,0))
def check(A,b,c,d):
 ax=lambda x:[sum(a*y for a,y in zip(row,x)) for row in A]
 bx=lambda x:sum(bi*xi for bi,xi in zip(b,x))
 cm=lambda *args:[prod(row)for row in zip(*args)]
 @cache
 def phi(t):return cm(*(ax(phi(s))for s in t)) if t else [F(1)]*6
 assert ax([F(1)]*6)==c and ax(c)==d
 assert [sum(b[i]*A[i][j]for i in range(j+1,6))for j in range(6)]==[b[j]*(1-c[j])for j in range(6)]
 assert b[1]!=0 and any(2*D-ci*ci for D,ci in zip(d[2:],c[2:]))
 for n in range(1,6):
  for t in trees(n):assert fac(t)*bx(phi(t))==1
 # In every witness evaluate all 20 grade-six weights, including the new mask relation.
 r=[fac(t)*bx(phi(t))-1 for t in trees(6)];assert any(r)
 u,v,k,w=c[1:5];f=lambda t:t*(t-u)*(t-v)
 e=ax(d);chi=720*bx(ax(ax(e)))
 assert chi!=0
 Y=b[5]*A[5][4]*A[4][3];theta=bx(ax(ax(e)))
 N4=bx([f(z)*(z-w)*(z-1)for z in c]);N5=bx([f(z)*(z-k)*(z-1)for z in c])
 assert (bx(cm(c,c,e))-(w+1)/30+w/24)*Y*f(k)==theta*N4
 assert N4-N5==(k-w)*bx([f(z)*(z-1)for z in c])
 q=[2*di-ci**2 for ci,di in zip(c,d)]
 assert bx(cm(q,q))==0
 assert all(bx([q[i]*c[i]**j for i in range(6)])==0 for j in range(3))
 return len(r)+17
count=0;witnesses=0
for m in (F(-11,5),F(-4,5),F(2,3)):
 for u in (F(1,10),F(1,11),F(1,12)):
  for v,k in ((F(1,3),F(4,5)),(F(2,5),F(7,8))):
   count+=check(*va(u,v,k,m,F(47,49)));witnesses+=1
assert witnesses==18 and count==666
print(f'Non-C2, exact-order-five rational D1 tableaus: {witnesses}; rooted-tree weights: {count}.')
