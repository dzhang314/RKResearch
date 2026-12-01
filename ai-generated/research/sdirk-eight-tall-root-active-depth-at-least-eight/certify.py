"""Exact original individual monomial readings and all tall-root cuts (stdlib)."""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from math import factorial

def add(a,b):
 c=a.copy()
 for k,q in b.items():c[k]=c.get(k,0)+q
 return {k:q for k,q in c.items() if q}
def scale(a,q):return {k:v*q for k,v in a.items() if v*q}
def tg(a):return {(i,j+1):v for (i,j),v in a.items()}
def N(a):return add({(i+1,j):v/F(i+1) for (i,j),v in a.items()},scale(tg(a),-1))
def M(a,r):return add({(i+1,j):6*v for (i,j),v in a.items()},add(scale(a,-r),scale(tg(a),2*r-6)))
def out(a):
 z={}
 for (i,j),v in a.items():z[j]=z.get(j,0)+v/F(i+1)
 return {k:v for k,v in z.items() if v}
def read(ordinals):
 v={(0,0):F(1)}
 for j in range(7):v=N(v) if j not in ordinals else M(v,ordinals[j])
 return scale(out(v),40320)
L={i:F(v) for i,v in enumerate([1,-56,1176,-11760,58800,-141120,141120,-40320])}
P={i:F(v) for i,v in enumerate([8,-336,4480,-22848,40320,-13440])}
B={i:F(v) for i,v in enumerate([1,-42,630,-4200,12600,-15120,5040])}
def rem(a,b):
 a=a.copy();db=max(b)
 while a and max(a)>=db:
  d=max(a)-db; q=-a[d+db]/b[db];a=add(a,{i+d:v*q for i,v in b.items()})
 return a
def gcd(a,b):
 while b:a,b=b,rem(a,b)
 return scale(a,1/a[max(a)])
def val(d,q):return sum(v*q**i for i,v in d.items())
def audit():
 assert gcd(L,P)==gcd(L,B)=={0:F(1)} and read({})==L
 # The 6-scaled unknown-mask calibration and L7 identity for a centred physical single mark.
 for r in range(7):assert read({r:r})==scale(L,6-2*r)
 # Exactly seven real possibilities, not seven decimal approximations.
 brackets=[(47,48),(70,71),(106,107),(169,170),(298,299),(639,640),(2169,2170)]
 for x,y in brackets:assert val(L,F(x,1000))*val(L,F(y,1000))<0
 assert len(brackets)==max(L);print('seven disjoint strict real sign brackets (numerators over 1000):',brackets)
 layouts=[]
 # Every 8-level positive composition of width at most 10; distinct physical clocks not assumed.
 for extras in [(),*((i,) for i in range(8)),*((i,j) for i in range(8) for j in range(i,8))]:
  sizes=[1+extras.count(i) for i in range(8)];sing=[i for i in range(1,7) if sizes[i]==1];assert len(sing)>=4
  for a,b,c,d in combinations(sing,4):
   # Right masks at a,b replace steps a,b. Left masks at c,d replace steps c-1,d-1.
   # All three tested words are genuine five-hop/two-mark targets, with cut c, cut b or split cuts b,c.
   for r,t in [(a,b),(c-1,d-1),(a,d-1)]:
    assert 1<=r<t<=5; w=read({r:r,t:t});q=r*(6-t)
    assert w==add(scale(P,q),scale(L,4*(3-r)*(3-t))) and q and gcd(L,w)=={0:F(1)}
   layouts.append((tuple(sizes),a,b,c,d))
 print('active widths 8/9/10: ordered level profiles',dict(sorted(Counter(sum(q) for q in {t[0] for t in layouts}).items())))
 print('ordered physical (profile, four interior singleton choices):',len(layouts),'and exact paid two-mark roles checked:',3*len(layouts))
 return layouts
if __name__=='__main__':audit()
