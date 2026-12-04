from functools import lru_cache
from fractions import Fraction as F
from math import comb,prod
@lru_cache(None)
def trees(n):
 if n==1:return [()]
 def fs(left,lo,tie):
  if left==0:yield ();return
  for k in range(lo,left+1):
   for t in trees(k):
    if k==lo and t<tie:continue
    for more in fs(left-k,k,t):yield (t,)+more
 return list(fs(n-1,1,()))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(fac(q)for q in t)
leaf=()
def join(u,v):return tuple(sorted(u+v))
def pad(t,j):return join(t,(leaf,)*j)
# A(A c^2-c^3/3), a formal difference of size-five trees.
f1=(((leaf,leaf),),);f2=((leaf,leaf,leaf),)
assert size(f1)==size(f2)==5 and F(5,fac(f1))-F(5,3*fac(f2))==0
nord=nc=0;mx={1:0,2:0};mxc=0
for n in range(1,12):
 for t in trees(n):
  nord+=1
  for j in (1,2):
   left=sum(((-1)**k*F(comb(j,k),fac(pad((t,),k)))for k in range(j+1)),F(0))
   right=sum(((-1)**k*F(comb(j+1,k),fac(pad(t,k)))for k in range(j+2)),F(0))/(j+1)
   assert left==right
   mx[j]=max(mx[j],size(pad((t,),j)),size(pad(t,j+1)))
  if n<=8:
   nc+=1
   for j in range(3):
    u=pad(join(f1,t),j);v=pad(join(f2,t),j)
    assert F(1,fac(u))-F(1,3*fac(v))==0
    mxc=max(mxc,size(u),size(v))
assert (nord,nc,mx[1],mx[2],mxc)==(3047,200,13,14,14)
print("All 3047 original rooted trees through SIZE eleven: the j=1 and j=2 adjoint identities have identical exact rational elementary weights on both sides; greatest sizes 13 and 14.")
print("All 200 original trees through SIZE eight: both terms of the concrete grade-five discrepancy cancel with zero, one, and two clock leaves; greatest size 14.")
print("A twenty-stage order-fourteen DIRK with at least four distinct nonzero-coordinate abscissae for b times a size-five zero-model discrepancy must have through-size-eight rank at most sixteen.")
print("The general strict codimension argument is field-linear, allows repeated stages and signed or vanishing pooled weights, and does not exclude the remaining rank-sixteen branch.")
