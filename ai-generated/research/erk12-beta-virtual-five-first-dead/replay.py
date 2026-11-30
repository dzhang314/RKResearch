"""Independent literal rational leaf-graft recurrence. Imports no builder."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import prod
from pathlib import Path

leaf=()
@lru_cache(None)
def order(t):return 1+sum(map(order,t))

def graft(t):
 yield tuple(sorted(t+(leaf,)))
 for i,u in enumerate(t):
  for g in graft(u):
   yield tuple(sorted(t[:i]+(g,)+t[i+1:]))

def catalog(n):
 T=[leaf];a=[leaf]
 for i in range(2,n+1):
  a=sorted({g for t in a for g in graft(t)})
  assert all(order(g)==i for g in a)
  T+=a
 return T

def literal():
 a=json.loads(Path(__file__).with_name('literal.json').read_text())
 A=[list(map(Q,w))for w in a['A']]
 p,c,r,theta=(list(map(Q,a[k]))for k in ('p','c','carrier','theta'))
 n=len(p)
 assert n==19 and all(len(row)==i for i,row in enumerate(A))
 assert [sum(row)for row in A]==c
 assert c[10:]==list(map(Q,['3/20','27/100','1/12','5/12','2/3','3/4','4/5','122408/196125','1']))
 assert p[0] and all(p[6:10]) and not any(p[1:6]+[p[10]]) and all(p[11:])
 assert A[11][10]==Q(11907,62500)
 return A,p,c,r,theta

def dot(y,v):return sum(a*b for a,b in zip(y,v,strict=True))
def prod_padded(y,v):return sum(a*v[i]for i,a in enumerate(y))
def adj(A,r):
 return [sum(r[i]*A[i][j]for i in range(j+1,len(A)))for j in range(len(A))]
def power(c,j):return [x**j for x in c]
def T(j,x):return sum(x**k for k in range(j+1))/Q((j+1)*(j+2))-x**(j+1)/Q(j+2)

def actual(A,shapes,through):
 V={};P={}
 for t in shapes:
  n=order(t)
  if n>through:break
  V[t]=[prod(P[u][i]for u in t)for i in range(len(A))]
  if n<through:P[t]=[n*prod_padded(row,V[t])for row in A]
 return V,P

def main():
 A,p,c,r,theta=literal()
 shapes=catalog(12)
 assert len(shapes)==7813
 V,P=actual(A,shapes,10)
 F=[t for t in V if order(t)<=9]
 assert len(F)==486
 assert all(dot(p,V[t])==Q(1,order(t)*(order(t)+1))for t in F)
 flats=[t for t in shapes if order(t)<=11 and all(order(u)<=5 for u in t)]
 assert len(flats)==572
 assert all(dot(p,[prod(P[u][i]for u in t)for i in range(19)])==Q(1,order(t)*(order(t)+1))for t in flats)
 assert all(dot(p,power(c,j))==Q(1,(j+1)*(j+2))for j in range(11))
 assert all(not dot(r,power(c,j))for j in range(8))
 assert adj(A,p)==[a*T(0,v)for a,v in zip(p,c,strict=True)]
 assert adj(A,[a*v for a,v in zip(p,c,strict=True)])==[a*T(1,v)+u for a,v,u in zip(p,c,r,strict=True)]
 R2=adj(A,[a*v*v for a,v in zip(p,c,strict=True)])
 R2_target=[a*T(2,v)for a,v in zip(p,c,strict=True)]
 RA=adj(A,r)
 assert all(not dot(r,V[t])for t in F if order(t)<=7)
 assert all(not dot(RA,V[t])and dot(R2,V[t])==dot(R2_target,V[t])for t in F if order(t)<=6)
 defect=dot(p,V[(leaf,leaf,leaf,(leaf,)*5)])-Q(1,110)
 assert Q('0.00000457618')<defect<Q('0.00000457619')
 print('Exact literal p9: 486 true conditions and all 572 flats through eleven; size-ten defect',defect,flush=True)
 print('Exact literal carrier R null through seven, and both full/graded adjoints agree.',flush=True)
 U=(-Q(1,2),-1,Q(1,2),1)
 assert [sum(p[i+6]*u**j for i,u in enumerate(U))for j in range(3)]==[sum(p[6:10]),0,0]
 assert [sum(r[i+6]*u**j for i,u in enumerate(U))for j in range(3)]==[sum(r[6:10]),0,0]
 assert not any(adj(A,theta))
 null_shapes=catalog(15)
 assert len(null_shapes)==141083
 old,Pold=actual(A[:10],null_shapes,15)
 assert all(not dot(theta[:10],old[t])for t in null_shapes)
 m=(leaf,)*4
 triple=(m,)*3
 assert order(triple)==16
 sep=dot(theta[:10],[v**3 for v in Pold[m]])
 assert sep!=0
 print('Exact Θ recurrence through fifteen: 141083 profiles; genuine size-sixteen triple separation',sep,flush=True)
if __name__=='__main__':main()
