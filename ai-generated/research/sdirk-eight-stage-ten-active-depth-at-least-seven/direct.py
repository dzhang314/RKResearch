"""Independent marked-word factorial model in divided-power basis, complete rational Euclid."""
from math import factorial
from fractions import Fraction as F
from itertools import combinations
def cut(v):
 while v and not v[-1]:v.pop()
 return v
def add(a,b):return cut([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def sc(a,s):return cut([x*s for x in a])
def euclid(a,b):
 ds=[]
 while b:
  ds.append(len(a)-1)
  while len(a)>=len(b):
   h=F(a[-1],b[-1]);d=len(a)-len(b);a=add(a,[0]*d+sc(b,-h))
  a,b=b,a
 return a,ds+[len(a)-1]
def run(g,word):
 v=[1]
 for cmd in word:
  if cmd=='J':v=add([0,*v],sc(v,-g))
  else:
   j=cmd;v=add([0,*[(i+1)*6*a for i,a in enumerate(v)]],sc(v,-(6*g+j*(1-2*g))))
 return sum((F(a,factorial(i+1)) for i,a in enumerate(v)),F(0))
def interp(vals):
 a=[];basis=[1];v=list(vals)
 for j in range(len(vals)):
  a=add(a,sc(basis,F(v[0],factorial(j))));basis=add([0,*basis],sc(basis,-j));v=[w-z for z,w in zip(v,v[1:])]
 return a
def main():
 L=interp([40320*run(g,'J'*7) for g in range(8)]);Z=interp([5040*run(g,'J'*6) for g in range(7)]);G,ds=euclid(L,Z);assert len(G)==1;print('original tall polys independent rational Euclid',ds)
 ref=None
 for r,s in combinations(range(1,6),2):
  w=['J']*r+[r]+['J']*(s-r-1)+[s]+['J']*(6-s)
  H=interp([40320*run(g,w) for g in range(8)])
  assert all(sum((a*g**j for j,a in enumerate(H)),F(0))==40320*run(g,w) for g in (-2,13))
  G,ds=euclid(L,H);assert len(G)==1
  reduced=sc(add(H,sc(L,-4*(3-r)*(3-s))),F(1,r*(6-s)))
  if ref is None:ref=reduced
  assert reduced==ref
  print('ordinals',r,s-1,'true levels',r,s,'original rational gcd degree zero',ds)
 print('common normalized remainder',list(map(int,ref)))
if __name__=='__main__':main()
