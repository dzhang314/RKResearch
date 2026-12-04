"""Exact six-row identities over Q(sqrt(5))(l,d), both real embeddings."""
import sympy as sy
from functools import lru_cache
from math import prod
K=sy.QQ.algebraic_field(sy.sqrt(5)).frac_field('l','d');l,d=K.gens
q=lambda n,m=1:K.from_sympy(sy.Rational(n,m))
O,Z=q(1),q(0);w,e=q(5,12),q(1,12)
def dot(v,u):return sum((a*b for a,b in zip(v,u)),Z)
def av(A,x):return [dot(row,x)for row in A]
def same(a,b):
 if isinstance(a,(list,tuple)):return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return not(a-b)
def prodv(v,w):return [a*b for a,b in zip(v,w)]
def mm(a,b):return [[dot(row,col)for col in zip(*b)]for row in a]
def build(u,l):
 return [row+[Z]*(6-len(row))for row in ([Z],[u/2,u/2],[u/6,(5-7*u)/6,e*2],
  [(36*l*u+5*u-5)/(6*(12*l-5)),(72*l*u-36*l-15*u+10)/(6*(12*l-5)),-5*(7*u-2)/(6*(12*l-5)),-(u-1)/2],
  [q(1,6),-(36*l*u-36*l-20*u+15)/6,-5*(u-1)/6,(12*l-5)*(u-1)/2,Z],
  [e,l,w,w-l,e,Z])]
@lru_cache(None)
def trees(n):
 if n==1:return ((),)
 small=[(s,t)for s in range(1,n)for t in trees(s)]
 def sub(k,start):
  if not k:yield ();return
  for j in range(start,len(small)):
   s,t=small[j]
   if s>k:break
   for v in sub(k-s,j):yield (t,)+v
 return tuple(sub(n-1,0))
def size(t):return 1+sum(size(a)for a in t)
def fact(t):return size(t)*prod(fact(a)for a in t)
def test(sign):
 rt=K.from_sympy(sy.sqrt(5))*sign;u=(5-rt)/10;v=1-u;c=[Z,u,v,u,O,O];ones=[O]*6;c2=prodv(c,c);c3=prodv(c,c2)
 A=build(u,l);reference=build(u,w/2);beta=A[5];assert same(av(A,ones),c)and same(av(A,c),[t*t/2 for t in c])
 h=[z-t**3/3 for z,t in zip(av(A,c2),c)];f=av(A,h);assert same(h,[Z,u**3/6,Z,-l*h[1]/(w-l),Z,Z])
 assert same(f[2],(O+rt)/1800)and same(f[4],-O/180)
 tau=(w/2)/(w-l);S=[[O if i==j else Z for j in range(6)]for i in range(6)];S[3][1],S[3][3]=1-tau,tau
 assert same(mm(A,S),mm(S,reference))
 @lru_cache(None)
 def phi(t):
  r=ones
  for z in t:r=prodv(r,av(A,phi(z)))
  return tuple(r)
 ns=[]
 for n in range(1,7):
  testset=trees(n);ns.append(len(testset))
  for t in testset:assert same(dot(beta,phi(t)),O/fact(t))
 assert ns==[1,1,2,4,9,20]
 B=[row.copy()for row in A];B[4]=[(1-e/d)*b+(e/d)*t for b,t in zip(beta,A[4])];B[5]=[e,l,w,w-l,d,e-d];be=B[5]
 assert same(av(B,ones),c)and same(av(B,c),[t*t/2 for t in c])and same(av(B,c2),av(A,c2))
 g=av(B,h);assert same([g[2],d*g[4],g[5]],[f[2],-O/2160,Z])
 assert same([dot(be,g),dot(be,prodv(c,g))],[Z,Z])
 r3=[t-z**4/4 for t,z in zip(av(B,c3),c)];assert same([r3[2],r3[4],r3[5]],[3*g[2],3*g[4],Z])
 assert same([dot(be,r3),dot(be,prodv(c,r3))],[Z,Z])
 assert same(B[4][4],(d-e)/(12*d))and same(dot(be,av(B,g)),(d-e)**2/(2160*d))
for sgn in(1,-1):test(sgn)
print('both Lobatto embeddings: all 37 original order-six conditions for the whole regular split family')
print('the physical six-by-six shear intertwines the two tableaux symbolically in the split parameter')
print('unknown endpoint weight d: d*f5=-1/2160, a55=(d-1/12)/(12d), beta^T A f=(d-1/12)^2/(2160d)')
