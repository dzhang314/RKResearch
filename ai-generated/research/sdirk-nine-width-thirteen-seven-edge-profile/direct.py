"""Independent subset expansion into integrations, x factors, and identity factors.
All work is in standard integers/Fractions; no source-model coefficient arithmetic."""
from fractions import Fraction as F
from math import factorial,comb
from itertools import combinations,product
def literal(g,w): # apply operation list, first symbol acts first
 z=F()
 for bits in product((0,1),repeat=len(w)):
  d=0;q=F(1)
  for live,op in zip(bits,w):
   if not live:q*=(-g if op=='N' else -7*g-op*(1-2*g))
   else:
    d+=1;q*=F(1,d) if op=='N' else 7
  z+=q/(d+1)
 return z
def plus(a,b):
 c=[(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
 while c and not c[-1]:c.pop()
 return c
def sm(a,k):return plus([],[v*k for v in a])
def interpolate(vals):
 b=[1];q=[]
 for i in range(len(vals)):
  q=plus(q,sm(b,F(vals[0],factorial(i))));b=plus([0]+b,sm(b,-i));vals=[v-u for u,v in zip(vals,vals[1:])]
 return q
def gcd(a,b):
 ds=[]
 while b:
  ds.append(len(a)-1)
  while len(a)>=len(b):
   a=plus(a,[0]*(len(a)-len(b))+sm(b,-F(a[-1],b[-1])))
  a,b=b,a
 return a,ds+[len(a)-1]
def hor(z,g):return sum((x*g**j for j,x in enumerate(z)),F())
def poly(w,s):
 q=interpolate([s*literal(g,w) for g in range(len(w)+1)])
 assert all(hor(q,g)==s*literal(g,w) for g in (-2,13));return q
def main():
 L=poly(['N']*8,factorial(9));M=poly(['N']*7,factorial(8));a,ds=gcd(L,M);assert len(a)==1
 print('Q-Euclid on tall pair',ds)
 for r in range(8):
  w=['N']*r+[r]+['N']*(7-r);assert poly(w,factorial(9))==sm(L,7-2*r)
 rep=None
 for r,s in combinations(range(1,7),2):
  w=['N']*r+[r]+['N']*(s-r-1)+[s]+['N']*(7-s);z=poly(w,factorial(9));a,ds=gcd(L,z);assert len(a)==1
  p=sm(plus(z,sm(L,-(7-2*r)*(7-2*s))),F(1,9*r*(7-s)))
  if rep is None:rep=p
  assert p==rep
  print('ordinals',r,s-1,'levels',r,s,'full rational Euclid degrees',ds)
 print('P reconstructed',list(map(int,rep)))
 # Independent exact Sturm root count, both unrestricted and on each listed open interval.
 S=[L,[i*L[i] for i in range(1,len(L))]]
 while True:
  a,b=S[-2:]
  while len(a)>=len(b):a=plus(a,[0]*(len(a)-len(b))+sm(b,-F(a[-1],b[-1])))
  if not a:break
  S.append(sm(a,-1))
 def variations(signs):
  nz=[x>0 for x in signs if x];return sum(x!=y for x,y in zip(nz,nz[1:]))
 va=variations([q[-1]*(-1)**(len(q)-1) for q in S]);vb=variations([q[-1] for q in S]);assert va-vb==8
 for x in (40,57,82,122,192,338,722,2442):
  lo,hi=F(x,1000),F(x+1,1000);assert variations([hor(q,lo)for q in S])-variations([hor(q,hi)for q in S])==1
 print('Sturm total and separately bracketed real roots',va-vb,8)
if __name__=='__main__':main()
