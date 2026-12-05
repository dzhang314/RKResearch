#!/usr/bin/env python3
"""Exact limiting tree weights, transported algebra, Laurent cap and rational RK replay."""
from functools import cache
from math import prod
import sympy as S
Q=S.Rational
eps=S.symbols('eps',real=True)
A=S.zeros(7)
rows=[
 [],[1],[0,Q(1,2)],[Q(1,3),Q(1,18),Q(1,81)],
 [-Q(14,15),-Q(14,45),-Q(32,405),Q(8,5)],
 [Q(259,16),Q(37,8),Q(13,12),-18,Q(45,16)],
 [Q(9325,32),Q(1343,16),Q(157,8),-333,Q(1395,32),-1],
]
for i,row in enumerate(rows):
 for j,x in enumerate(row):A[i,j]=x
b=S.Matrix([[Q(219,1120),Q(9,560),Q(1,840),Q(81,280),Q(81,224),Q(43,280),-Q(1,140)]])
one=S.Matrix([1,0,0,1,1,1,0])
T=S.eye(7);T[1,0]=1;T[1,1]=eps;T[2,0]=1;T[2,1]=2*eps;T[2,2]=2*eps**2
T[6,5]=1;T[6,6]=eps
def mult(a,b):
 # Newton -> monomials, polynomial product, monic reduction, back.
 U=[a[0],a[1]-eps*a[2],a[2]];V=[b[0],b[1]-eps*b[2],b[2]]
 p=[sum(U[i]*V[j]for i in range(3)for j in range(3)if i+j==k)for k in range(5)]
 # X^3=3eps X^2-2eps² X and X^4=7eps² X^2-6eps³ X.
 p[1]-=2*eps**2*p[3]+6*eps**3*p[4]
 p[2]+=3*eps*p[3]+7*eps**2*p[4]
 return S.Matrix([p[0],p[1]+eps*p[2],p[2],a[3]*b[3],a[4]*b[4],
                  a[5]*b[5],a[5]*b[6]+a[6]*b[5]+eps*a[6]*b[6]]).applyfunc(S.expand)
def equal(a,b):
 assert all(S.cancel(x-y)==0 for x,y in zip(a,b))
aa=S.Matrix([*S.symbols('a1:8')]);bb=S.Matrix([*S.symbols('b1:8')])
equal(T*mult(aa,bb),(T*aa).multiply_elementwise(T*bb))
equal(T*one,S.ones(7,1));equal(A*one,S.Matrix([0,1,0,Q(1,3),Q(2,3),1,1]))
equal(A*(A*one),mult(A*one,A*one).subs(eps,0)/2)
print('Transported polynomial multiplication and limiting stage-order identity pass.')

@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*prod(map(fac,t))
@cache
def trees(n):
 if n==1:return ((),)
 choices=[t for k in range(1,n)for t in trees(k)]
 def part(r,start):
  if not r:yield ();return
  for j in range(start,len(choices)):
   t=choices[j];q=size(t)
   if q<=r:
    for rest in part(r-q,j):yield (t,)+rest
 return tuple(part(n-1,0))
@cache
def phi(t):
 ans=one
 for s in t:ans=mult(ans,av(s))
 return ans
@cache
def av(t):return (A*phi(t)).applyfunc(S.expand)
all_t=[t for n in range(1,8)for t in trees(n)]
assert len(all_t)==85
residual={t:S.expand(fac(t)*(b*phi(t))[0]-1)for t in all_t}
assert all(r.subs(eps,0)==0 for r in residual.values())
maxlin=[max(abs(residual[t].coeff(eps,1))for t in trees(n))for n in range(1,8)]
assert maxlin==[0,0,Q(3,112),Q(5,28),Q(23,56),Q(117,112),4]
print('All 85 exact limiting weights pass; grade-wise largest linear coefficients:',maxlin)

# Physical tableau and its Laurent residues.
R=(T*A*T.inv()).applyfunc(S.cancel);br=(b*T.inv()).applyfunc(S.cancel)
assert all(R[i,j]==0 for i in range(7)for j in range(i,7))
equal(R*S.ones(7,1),S.Matrix([0,eps,2*eps,Q(1,3),Q(2,3),1,1+eps]))
leadA=R.applyfunc(lambda z:S.cancel(eps**2*z).subs(eps,0))
leadb=br.applyfunc(lambda z:S.cancel(eps**2*z).subs(eps,0))
ans=S.zeros(7);ans[3,0:3]=S.Matrix([[Q(1,162),-Q(1,81),Q(1,162)]])
ans[4,0:3]=S.Matrix([[-Q(16,405),Q(32,405),-Q(16,405)]])
for i in (5,6):ans[i,0:3]=S.Matrix([[Q(13,24),-Q(13,12),Q(13,24)]])
assert leadA==ans and leadb==S.Matrix([[Q(1,1680),-Q(1,840),Q(1,1680),0,0,0,0]])
assert max(abs(z)for z in [*leadA,*leadb])==Q(13,12)
assert all(S.denom(S.cancel(eps**2*z)).subs(eps,0)!=0 for z in [*R,*br])
print('Laurent leading coefficient cap 13/12 and all physical clocks pass.')

# Direct ordinary-stage weights, independent of confluent multiplication.
for n in (100,1000,10000,100000):
 t=Q(1,n);A1=R.subs(eps,t);b1=br.subs(eps,t)
 @cache
 def ph(tree):
  out=S.ones(7,1)
  for child in tree:out=out.multiply_elementwise(A1*ph(child))
  return out
 vals=[]
 for tree in all_t:
  q=fac(tree)*(b1*ph(tree))[0]-1
  assert q==residual[tree].subs(eps,t)
  vals.append(abs(q))
 delta=max(vals);M=max(1,*map(abs,list(A1)+list(b1)))
 print('eps=1/%d; delta/eps %.9g; M*eps^2 %.9g; delta^2*M %.9g'%(n,float(delta/t),float(M*t*t),float(delta*delta*M)))
print('Direct exact-rational ordinary tableau replay: 340 tree weights pass.')
