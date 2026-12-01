"""Independently search both literal reverse prefixes and integrate in the cubic quotient without a field primality assumption."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from fractions import Fraction as F
R=Path(__file__).resolve().parent;o=SourceFileLoader('literal',str(R.parent/'sdirk-eight-depth-seven-no-singleton-first/direct.py')).load_module()
def rem(a,p):
 a=a[:]
 while len(a)>3:
  y=a.pop();a[-1]=(a[-1]+6*y)%p;a[-2]=(a[-2]-3*y)%p;a[-3]=(a[-3]-4*y)%p
 return tuple(x%p for x in a+[0]*(3-len(a)))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sc(x,v):return tuple(a*v for a in x)
def mul(x,y,p):
 a=[0]*5
 for i,v in enumerate(x):
  for j,w in enumerate(y):a[i+j]+=v*w
 return rem(a,p)
def run(p,g):
 old=o.test(p,g);cl=[(1-c)%p for c in old['c']];a=(1,0,0);z=(0,0,0);T=(0,1,0);ss=add((2,0,0),add((6,0,0),sc(T,-1)));st=add(add((10,0,0),sc(T,-7)),mul(T,T,p));q=[sc(st,g*g),sc(ss,-g),a]
 for x in cl:q=[add(v,sc(w,-x)) for v,w in zip([z]+q,q+[z])]
 nod=z
 for i,f in enumerate(q):nod=add(nod,sc(f,pow(i+1,-1,p)))
 nod=rem(list(nod),p);ct=(79,10,17) if p==101 else (26,13,19);assert nod==ct;inv=(6,70,38) if p==101 else (64,84,27)
 assert mul(nod,inv,p)==a
 print('literal cubic quotient at',p,g,'five reflected clocks',cl,'integral',nod,'inverse',inv)
for p,g in ((101,17),(103,3)):run(p,g)
