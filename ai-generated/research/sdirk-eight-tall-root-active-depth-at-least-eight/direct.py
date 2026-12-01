"""Independent literal path products, filtered matrix rows, and inter-cut cancellation; stdlib."""
from itertools import combinations,combinations_with_replacement
from collections import Counter
from math import prod
from random import Random

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def flow(N,x):return [dot(q,x) for q in N]
def hop(N,x,k):
 for _ in range(k):x=flow(N,x)
 return x
def row(N,w,k):return hop(tuple(zip(*N)),w,k)
def pathread(N,w,cc,marks):
 # A mark replaces a slot, and hence acts on the physical vertex represented by
 # the number of genuine hops already taken. Nonterminals may have nonzero b.
 f=len(N); z=0; h=7-len(marks)
 for p in combinations(range(f),h+1):
  v=w[p[-1]]*prod(N[j][i] for i,j in zip(p,p[1:]))
  if not v:continue
  t=0
  for step in range(7):
   if step in marks:v*=cc[p[t]]-marks[step]
   else:t+=1
  z+=v
 return z
def apply(N,cc,marks,x,lo,hi,back=False):
 if back:N=tuple(zip(*N))
 for i in (reversed(range(lo,hi)) if back else range(lo,hi)):
  x=[(c-marks[i])*t for c,t in zip(cc,x)] if i in marks else flow(N,x)
 return x
def test(nlev,a,b,c,d,cancel,seed):
 rng=Random(seed);lev=[v for v,n in enumerate(nlev) for _ in range(n)];f=len(lev);one=[1]*f
 ia,ib,ic,id=map(lev.index,[a,b,c,d]);g=-2;N=[[rng.choice([-4,-3,-2,1,2,3,5]) if lev[j]<lev[i] else 0 for j in range(f)] for i in range(f)]
 w=[rng.choice([-4,-2,1,2,3,4]) for _ in range(f)];em=[int(i==ib) for i in range(f)]
 if cancel:
  near=hop(N,em,c-b-1); cols=[j for j in range(f) if lev[j]==c-1]; nz=[j for j in cols if near[j]]
  if nz:
   j=nz[0]; before=sum(N[ic][h]*near[h] for h in cols if j!=h); pivot=near[j]
   for h in cols:N[ic][h]*=pivot
   N[ic][j]=-before
 cc=[g+sum(rr) for rr in N]; xb=hop(N,one,b)[ib];yc=row(N,w,7-c)[ic];trans=hop(N,em,c-b)[ic]
 if cancel: assert trans==0
 # Only the true actual b,c rows are cut. Nonzero stages off the cuts are neither merged nor normalized.
 assert hop(N,one,c)[ic]==trans*xb and row(N,w,7-b)[ib]==yc*trans
 for k,ix,sites,side in [(b,ib,(c,d),'L'),(c,ic,(a,b),'R')]:
  for h in range(3):
   for q in combinations(sites,h):
    mk={v-1 if side=='L' else v:cc[lev.index(v)] for v in q}
    u=apply(N,cc,mk,one,0,k);v=apply(N,cc,mk,w,k,7,True)
    assert all(not u[j] for j in range(f) if lev[j]<k) and all(not v[j] for j in range(f) if lev[j]>k)
    assert pathread(N,w,cc,mk)==u[ix]*v[ix]
 for early in [False,True]:
  for late in [False,True]:
   mk={};
   if early:mk[a]=cc[ia]
   if late:mk[d-1]=cc[id]
   u=apply(N,cc,mk,one,0,b);v=apply(N,cc,mk,w,c,7,True)
   assert pathread(N,w,cc,mk)==v[ic]*trans*u[ib]
 live=sum(bool(w[p[-1]]*prod(N[j][i] for i,j in zip(p,p[1:]))) for p in combinations(range(f),8))
 return live
if __name__=='__main__':
 stats=Counter();example=None
 for k in range(3):
  for ex in combinations_with_replacement(range(8),k):
   lev=tuple(1+ex.count(i) for i in range(8)); sing=[i for i in range(1,7) if lev[i]==1];
   for a,b,c,d in combinations(sing,4):
    for zero in (0,1):
     count=test(lev,a,b,c,d,zero,1+sum((i+1)*w for i,w in enumerate(lev))+a+7*b+c+11*d);stats[zero]+=1
     if zero and count:stats['zero_transfer_but_live']+=1;example=example or (lev,(a,b,c,d),count)
 print('independent sparse path controls, unrestricted / forced zero middle:',stats[0],stats[1]);print('forced-zero middle controls with actual nonzero seven-edge paths:',stats['zero_transfer_but_live']);print('first such level widths, cuts and live paths:',example)
 assert example
