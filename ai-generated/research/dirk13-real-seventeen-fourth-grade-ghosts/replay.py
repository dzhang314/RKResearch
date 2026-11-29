"""Finite integer certificate for all conjugates of the seven-node left Radau matrix."""
from math import isqrt, prod
p=40849
J=[7,-168,1260,-4200,6930,-5544,1716]
X=[0,30310,20819,9891,8685,8419,435]
def mul(a,b):
 q=[0]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  for j,w in enumerate(b):q[i+j]=(q[i+j]+v*w)%p
 return q
def hull(xs):
 h=[1]
 for s in xs:h=mul(h,[(-s)%p,1])
 return h
def val(q,x):return sum(s*pow(x,i,p) for i,s in enumerate(q))%p
assert all(p%d for d in range(2,isqrt(p)+1))
assert len(set(X))==7 and 0 in X and (1716*prod(range(1,8)))%p
assert [1716*v%p for v in hull(X)]==[v%p for v in [0]+J]
n=0
for j,z in enumerate(X):
 h=hull(X[:j]+X[j+1:]); assert val(h,z)
 A=[0]+[w*pow(k+1,-1,p)%p for k,w in enumerate(h)]
 row=[val(A,u) for u in X]
 assert row[0]==0 and all(row[1:]); n+=len(row)-1
 print('cardinal omitted',z,'primitive at seven abscissae',row)
assert n==42
print('prime 40849; seven distinct forward Radau roots; all 42 nonorigin integrated-cardinal values nonzero.')
