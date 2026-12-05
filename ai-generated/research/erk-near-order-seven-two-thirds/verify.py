#!/usr/bin/env python3
"""Independent exact transported-product, quadratic-residual and Laurent replay."""
from functools import cache
from math import prod
import sympy as S
Q=S.Rational
h=S.symbols('h', real=True)
a0=[
 [],[1],[0,Q(1,2)],[Q(1,3),Q(1,18),Q(1,81)],
 [-Q(49,5),-Q(31,10),-Q(13,15),Q(54,5)],
 [-Q(1704,25),-Q(543,25),-Q(156,25),Q(3483,50),-Q(1,2)],
 [-Q(2994,125),-Q(1173,125),-Q(441,125),Q(9801,500),Q(87,20),-1],
]
a1=[
 [],[0],[0,0],[0,0,-Q(2,243)],
 [-Q(1478,25),-Q(476,25),-Q(416,75),Q(1503,25)],
 [-Q(8097,125),-Q(5873,250),-Q(3089,375),Q(30213,500),Q(87,20)],
 [-Q(298921,625),-Q(95407,625),-Q(172469,3750),Q(2474793,5000),-Q(3337,200),0],
]
A=S.zeros(7)
for i,(r,s) in enumerate(zip(a0,a1)):
 for j,(u,v) in enumerate(zip(r,s)):A[i,j]=u+h*v
b0=[-Q(1,70),-Q(1,35),-Q(1,210),Q(729,1120),Q(407,1120),-Q(29,560),Q(1,168)]
b1=[-Q(319,420),-Q(83,420),-Q(17,420),Q(2187,2240),-Q(1457,6720),-Q(461,1680),Q(19,840)]
b=S.Matrix([[u+h*v for u,v in zip(b0,b1)]])
c=S.Matrix([0,h*h,h,Q(1,3),1+h,1,1+h*h]);one=S.Matrix([1,0,0,1,1,0,0])
T=S.eye(7);T[1,0]=1;T[1,1]=h*h;T[2,0]=1;T[2,1]=h;T[2,2]=h*h*(1-h)
T[5,4]=1;T[5,5]=-h;T[6,4]=1;T[6,5]=-h+h*h;T[6,6]=-h**3*(1-h)
def triple(a,b,u,v):
 A=[a[0],a[1]-u*a[2],a[2]];B=[b[0],b[1]-u*b[2],b[2]]
 p=[sum(A[i]*B[j]for i in range(3)for j in range(3)if i+j==k)for k in range(5)]
 # Modulo X(X-u)(X-v).
 p[1]-=u*v*p[3]+(u+v)*u*v*p[4]
 p[2]+=(u+v)*p[3]+((u+v)**2-u*v)*p[4]
 return [p[0],p[1]+u*p[2],p[2]]
def mult(a,b):
 return S.Matrix([*triple(a[:3],b[:3],h*h,h),a[3]*b[3],
   *triple(a[4:],b[4:],-h,-h+h*h)]).applyfunc(S.expand)
def eq(a,b):
 assert all(S.cancel(x-y)==0 for x,y in zip(a,b))
aa=S.Matrix([*S.symbols('a1:8')]);bb=S.Matrix([*S.symbols('b1:8')])
eq(T*mult(aa,bb),(T*aa).multiply_elementwise(T*bb))
eq(T*one,S.ones(7,1));eq(T*A*one,c)
print('Symbolic Newton product and physical clock equality pass.')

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
@cache
def phi(t):
 ans=one
 for s in t:ans=mult(ans,av(s))
 return ans
@cache
def av(t):return (A*phi(t)).applyfunc(S.expand)
ts=[t for n in range(1,8)for t in trees(n)]
assert len(ts)==85
res={t:S.expand(fac(t)*(b*phi(t))[0]-1)for t in ts}
assert all(r.coeff(h,0)==0 and r.coeff(h,1)==0 for r in res.values())
maxquad=[max(abs(res[t].coeff(h,2))for t in trees(n))for n in range(1,8)]
assert maxquad==[0,Q(1457,3360),Q(22801,5600),Q(523993,30000),Q(36173197,630000),Q(653731,5250),Q(1919473,11250)]
print('All 85 constant and first-order residual coefficients zero.')
print('Largest quadratic coefficients by grade:',maxquad)

Aphys=(T*A*T.inv()).applyfunc(S.cancel);bphys=(b*T.inv()).applyfunc(S.cancel)
assert all(Aphys[i,j]==0 for i in range(7)for j in range(i,7));eq(Aphys*S.ones(7,1),c)
A3=Aphys.applyfunc(lambda z:S.cancel(h**3*z).subs(h,0));b3=bphys.applyfunc(lambda z:S.cancel(h**3*z).subs(h,0))
expect=S.zeros(7);expect[3,0:2]=S.Matrix([[Q(1,81),-Q(1,81)]])
for i in (4,5,6):expect[i,0:2]=S.Matrix([[-Q(13,15),Q(13,15)]])
assert A3==expect
assert b3==S.Matrix([[-Q(1,210),Q(1,210),0,0,0,Q(1,168),-Q(1,168)]])
assert max(map(abs,list(A3)+list(b3)))==Q(13,15)
assert all(S.denom(S.cancel(h**3*z)).subs(h,0)!=0 for z in list(Aphys)+list(bphys))
print('Exact Laurent residue: M h^3 -> 13/15.')
for n in (1000,10000,100000,1000000):
 e=Q(1,n);Ar=Aphys.subs(h,e);br=bphys.subs(h,e)
 @cache
 def ph(t):
  a=S.ones(7,1)
  for s in t:a=a.multiply_elementwise(Ar*ph(s))
  return a
 vals=[]
 for t in ts:
  r=fac(t)*(br*ph(t))[0]-1
  assert r==res[t].subs(h,e)
  vals.append(abs(r))
 delta=max(vals);M=max(1,*map(abs,list(Ar)+list(br)))
 print('h=1/%d; delta/h²=%.12g; M h³=%.12g'%(n,float(delta/e**2),float(M*e**3)))
print('Direct ordinary rational tableau replay: 340 weights passed.')
