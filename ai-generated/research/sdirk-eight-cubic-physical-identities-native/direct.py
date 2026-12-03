"""Literal rooted columns on chronological matrices; no file imports or symbolic algebra."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from itertools import product
rng=Random(809113)
leaf=()
def order(t):return 1+sum(map(order,t))
def forest(t):return prod(order(u)*forest(u) for u in t)
def prod(z):
 v=1
 for a in z:v*=a
 return v
def plus(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def times(a,u):return [a*x for x in u]
def comp(a,b):return [x*y for x,y in zip(a,b)]
def Aop(A,u):return [sum(c*x for c,x in zip(row,u)) for row in A]
def Phi(t,A):
 if t==leaf:return [1]*len(A)
 out=[1]*len(A)
 for u in t:out=comp(out,Aop(A,Phi(u,A)))
 return out
def norm(t,A):return times(forest(t),Phi(t,A))
def rank(cols):
 piv={}
 for v in cols:
  v=list(map(F,v))
  for i,u in sorted(piv.items()):
   e=v[i]
   if e:v=sub(v,times(e,u))
  if any(v):
   i=next(j for j,x in enumerate(v)if x)
   piv[i]=times(1/v[i],v)
 return len(piv)
# All rooted trees of orders 1,2,3,4 by combinatorial construction; skip
# plane reorderings (but keep each distinct rooted branching).
ts={1:[()]}
for n in range(2,5):
 cand=[t for r in range(1,n) for t in ts[r]]; out=[]
 def walk(start,left,children):
  if left==0:out.append(tuple(children));return
  for k in range(start,len(cand)):
   w=order(cand[k])
   if w<=left:walk(k,left-w,children+[cand[k]])
 walk(0,n-1,[]);ts[n]=out
assert list(map(len,ts.values()))==[1,1,2,4]
cnt=Counter();zero_witness=None
for n in range(2,9):
 for y in range(1,n):
  for g in (-3,-1,1,2):
   for case in range(5):
    A=[[0]*n for _ in range(n)]
    for i in range(n):
     A[i][i]=g
     for j in range(i):A[i][j]=rng.randrange(-3,4)
     if i and i<y:A[i][0]=-sum(A[i][1:i])
     if i==y:
      t=(-2,-1,1,2,3)[case];A[i][0]=t-sum(A[i][1:i])
    one=[1]*n;c=Aop(A,one);h=sub(c,times(g,one));N=lambda u:sub(Aop(A,u),times(g,u))
    A1=Aop(A,c);c2=comp(c,c)
    # Rooted columns of orders three and four, original forest factorials.
    D=sub(times(2,A1),c2)
    d3=sub(times(3,Aop(A,c2)),comp(c2,c))
    nd=N(D);beta=2*(g*c[y]+(c[y]-g)*g)-c[y]*c[y]
    first=sub(times(g*g,comp(h,D)),times(beta,nd));cubic=sub(sub(d3,Aop(A,D)),comp(c,D))
    shifted=sub(times(2,N(comp(h,h))),plus(N(N(h)),comp(h,N(h))))
    raw=sub(times(2,Aop(A,c2)),plus(Aop(A,A1),comp(c,A1)))
    assert cubic==times(2,raw) and shifted==raw
    assert c[:y]==[g]*y and c[y]!=g
    assert all(a==b==0 for a,b in zip(first[:y+1],cubic[:y+1]))
    assert D[0]==g*g and nd[0]==0 and nd[y]==(c[y]-g)*g*g!=0
    # Read the entire literal graded zeroSpace3, not just the two
    # manufactured residuals. At each fixed order subtract a genuine
    # normalized reference tree; all grade-at-most-three differences
    # arise from these columns.
    basis=[sub(norm(t,A),norm(ts[k][0],A)) for k in range(1,5) for t in ts[k][1:]]
    r=rank(basis);assert r>=2 and rank([*basis,D,nd,first,cubic])==r
    if r==2:assert all(x==0 for x in first+cubic)
    if r>2 and any(first+cubic) and zero_witness is None:zero_witness=(n,y,g)
    cnt[r]+=1
assert zero_witness is not None and cnt[2]>0
print('normalized rooted trees by order:',[len(ts[k])for k in range(1,5)])
print('chronological prefix fixtures:',sum(cnt.values()),'exact true defect ranks:',sorted(cnt.items()))
print('both calibrated residuals vanish at every tested two-dimensional true defect space')
print('strictly larger defect space with failed global identity:',zero_witness)
