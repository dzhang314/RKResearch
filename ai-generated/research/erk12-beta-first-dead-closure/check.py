from fractions import Fraction as Q
from math import prod
J=[Q(-1,132),Q(5,33),Q(-10,11),Q(25,11),Q(-5,2),Q(1)]
def ev(A,x):
 r=Q(0)
 for a in reversed(A):r=r*x+a
 return r
def ell(A):return sum(a*Q(1,(i+1)*(i+2))for i,a in enumerate(A))
def mul(A,B):
 r=[Q(0)]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):r[i+j]+=a*b
 return r
def add(A,B):
 r=[Q(0)]*max(len(A),len(B))
 for i,a in enumerate(A):r[i]+=a
 for i,a in enumerate(B):r[i]+=a
 return r
def sc(A,a):return [a*b for b in A]
R=[Q(0)]+J
assert all(not ell([Q(0)]*j+R)for j in range(5))
q0=ell(J)/J[0]
assert q0>0 and ell(mul(J,J))==q0*J[0]**2
assert all(ev(J,Q(a,1000))*ev(J,Q(b,1000))<0 for a,b in [(84,86),(265,267),(499,501),(734,735),(915,916)])
B=[Q(17,120),Q(0),Q(125,264),Q(343,1320),Q(1,8)]
C=[Q(0),Q(1,5),Q(2,5),Q(5,7),Q(1)]
assert sum(w*x**4 for w,x in zip(B,C,strict=True))-Q(1,5)==Q(1,210)
e=Q(11,20)
f4=mul(mul([Q(0),1],[-e,1]),[-e/2,1])
I=[Q(0)]+[a/Q(j+1)for j,a in enumerate(f4)]
assert I==sc(mul([Q(0),0,1],mul([-e,1],[-e,1])),Q(1,4))
T=lambda j:[Q(1,(j+1)*(j+2))]*(j+1)+[Q(-1,j+2)]
for j in range(3):
 q=add(T(j+1),sc([0]+T(j),-1))
 for k,a in enumerate(T(j)):q=add(q,sc(T(k),-a))
 assert not any(q)
print('Exact rational Christoffel and Radau identities, B intercept 1/210, dead f4 integral, and three rooted Fubini adjoints pass.')
