"""Independent standard-library rational identities for the general obstruction."""
from fractions import Fraction as Q
from math import prod
J=[Q(-1,132),Q(5,33),Q(-10,11),Q(25,11),Q(-5,2),Q(1)]
def ev(A,x):
 r=Q(0)
 for a in reversed(A):r=r*x+a
 return r
def ell(A):return sum(a*Q(1,(i+1)*(i+2))for i,a in enumerate(A))
def mul(A,B):
 ans=[Q(0)]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):ans[i+j]+=a*b
 return ans
def add(A,B):
 r=[Q(0)]*max(len(A),len(B))
 for i,a in enumerate(A):r[i]+=a
 for i,a in enumerate(B):r[i]+=a
 return r
def scale(A,a):return [a*b for b in A]
R=[Q(0)]+J
assert all(not ell([Q(0)]*j+R)for j in range(5))
q0=ell(J)/J[0]
assert q0>0 and ell(mul(J,J))==q0*J[0]**2
for a,b in [(84,86),(265,267),(499,501),(734,735),(915,916)]:
 assert ev(J,Q(a,1000))*ev(J,Q(b,1000))<0
B=list(map(Q,[Q(17,120),0,Q(125,264),Q(343,1320),Q(1,8)]))
c=list(map(Q,[0,Q(1,5),Q(2,5),Q(5,7),1]))
assert sum(w*x**4 for w,x in zip(B,c,strict=True))-Q(1,5)==Q(1,210)
T=lambda j:[Q(1,(j+1)*(j+2))]*(j+1)+[Q(-1,j+2)]
assert not any(add(add(T(1),scale(T(0),-1)),[Q(1,3),Q(-2,3),Q(1,3)]))
assert T(0)==[Q(1,2),Q(-1,2)]
print('Exact rational Radau/Christoffel guards, old five-bush intercept 1/210, and literal two-density polynomials pass.')
