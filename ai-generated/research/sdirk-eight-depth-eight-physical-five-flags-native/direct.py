"""Literal stage-coordinate scans and rational polynomial integration for the two five-slot flags."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,product
from random import Random
rng=Random(38294)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def subsets(l):
 return [a for n in range(len(l)+1)for a in combinations(l,n)]
physical=0;zeros=0;signed=0;skips=0
for m,seed in product((3,4,5),range(12)):
 h=[i for i in range(9)for _ in range(1+(m==i))];n=len(h)
 C=[rng.randrange(-3,4)for _ in h];N=[[rng.randrange(-2,3)if a>b else 0 for b in h]for a in h]
 b=[rng.randrange(-2,3)for i in h];low=[(rng.randrange(-2,3)if j<=5 else 0)for j in h]
 high=[(rng.randrange(-2,3)if j>=3 else 0)for j in h]
 skips+=sum(int(N[i][j]!=0 and h[i]>1+h[j])for i in range(n)for j in range(n))
 for rev in (False,True):
  # Signed window in the original chronological order: h=0..5, low is a row.
  s,H=(0,5)if rev else(3,8);V=([1]*n if rev else high);U=(low if rev else b)
  @lru_cache(None)
  def read(early,late):
   f=V
   for i in range(s,H):
    t=i if i in early else i+1 if i+1 in late else None
    if t is None:f=[dot(row,f)for row in N]
    else:
     a=C[h.index(t)];f=[(x-a)*v for x,v in zip(C,f)]
   return dot(U,f)
  for k in range(s,H+1):
   if k==m:continue
   L=[i for i in range(s,k)if i!=m];R=[i for i in range(k+1,H+1)if i!=m]
   for e,t in product(subsets(L),subsets(R)):
    w,ex,rt,z=read((),()),read(e,()),read((),t),read(e,t)
    assert w*z==ex*rt
    zeros+=int(w==0);physical+=1;signed+=int(rev)
def model(g,w):
 p=[Q(1)]
 for a in w:
  q=[Q(0)]*(len(p)+1)
  for i,b in enumerate(p):
   if a is None:q[i+1]+=b/(i+1);q[i]-=g*b
   else:q[i+1]+=b;q[i]-=a*b
  p=q
 return sum(b/(i+1)for i,b in enumerate(p))
scalar=0
for g,t in product((Q(-2,3),Q(0),Q(3,7)),(Q(-1,2),Q(0),Q(3,5))):
 sl=g*g*(3*t-2*g);fc=4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
 for mask in product((False,True),repeat=5):
  w=[(Q(2*i-3,i+2)if bit else None)for i,bit in enumerate(mask)]
  r=[None if a is None else 1-a for a in w[::-1]]
  front=sl*model(g,[None,g+t]+w)-fc*model(g,[None,None]+w)
  rear=-sl*model(g,r+[1-g-t,None])-fc*model(g,r+[None,None])
  assert front==(-1)**sum(mask)*rear;scalar+=1
print(physical,'literal five-slot determinant masks;',signed,'signed chronological cases,',zeros,'zero unmarked reads and',skips,'nonzero skipping taps.')
print(scalar,'exact rational polynomial signed reversals, all 32 masks at each of nine head parameters, including zero.')
