"""Original polynomial identities, computed with the Python standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial,comb
def tidy(f):return {k:v for k,v in f.items() if v}
def merge(a,b):return tidy({k:a.get(k,0)+b.get(k,0) for k in set(a)|set(b)})
def sc(a,q):return tidy({k:v*q for k,v in a.items()})
def shift(a,x,g):return {(i+x,j+g):v for (i,j),v in a.items()}
one={(0,0):F(1)}
def J(a):return merge({(i+1,j):v/(i+1) for (i,j),v in a.items()},sc(shift(a,0,1),-1))
def run(a,n):
 for _ in range(n):a=J(a)
 return a
def I(a):
 c={}
 for (i,j),v in a.items():c[j]=c.get(j,0)+v/(i+1)
 return tidy(c)
def clock(a,n):return merge(sc(shift(a,1,0),6),merge(sc(a,-n),sc(shift(a,0,1),2*n-6)))
def listed(a):return [a.get(i,0) for i in range(1+max(a))]
def crem(a,b,p):
 a=[int(v)%p for v in a];b=[int(v)%p for v in b]
 while a and not a[-1]:a.pop()
 while b and not b[-1]:b.pop()
 while len(a)>=len(b):
  h=a[-1]*pow(b[-1],-1,p)%p;d=len(a)-len(b)
  for i,v in enumerate(b):a[d+i]=(a[d+i]-v*h)%p
  while a and not a[-1]:a.pop()
 return a
def checks():
 L=[1,-56,1176,-11760,58800,-141120,141120,-40320];P=[8,-336,4480,-22848,40320,-13440]
 ld=dict(enumerate(L));pd=dict(enumerate(P));C=I(run(one,6))
 assert sc(I(run(one,7)),40320)==ld
 # Degree preservation at p=11 for both actual gcd pairs.
 for key,v in [('maximal paths',listed(sc(C,5040))),('two marks',P)]:
  a,b=[i%11 for i in L],[int(t)%11 for t in v];assert a[-1] and b[-1];degs=[len(a)-1]
  while b:degs.append(len(b)-1);a,b=b,crem(a,b,11)
  assert len(a)==1;print(key,'full-degree Euclid mod 11',degs)
 for r in range(7):
  # A singleton clock target = (g+r(1-2g)/6) lambda6 on the lambda7 locus.
  m=sc(I(run(shift(run(one,r),1,0),6-r)),6);a=merge(sc(C,r),{j+1:(6-2*r)*v for j,v in C.items()})
  assert merge(m,sc(a,-1))==sc(ld,F(6-2*r,40320))
 for r,s in combinations(range(7),2):
  h=sc(I(run(clock(run(clock(run(one,r),r),s-r-1),s),6-s)),40320)
  assert h==merge(sc(pd,r*(6-s)),sc(ld,4*(3-r)*(3-s)))
 print('all seven single marks and all 21 ordered double marks (10 interior) agree over Q[g]')
 # Exhaust the seven block positions of every six-hop and five-hop path, not a particular nonzero route.
 for r,s in combinations(range(1,6),2):
  for skip in range(7):
   path=[j for j in range(7) if j!=skip]
   assert path[r]==r or path[s-1]==s
 patterns=[]
 for blocks in combinations(range(7),3):
  singles=set(range(7))-set(blocks)
  assert len(singles&set(range(1,6)))>=2;patterns.append(blocks)
 print('all 70 interior-pair/skipped-level paths and all',len(patterns),'width-ten triple-match block patterns covered')
if __name__=='__main__':checks()
