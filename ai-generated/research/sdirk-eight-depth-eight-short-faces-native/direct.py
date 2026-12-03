"""No FLINT: decode the literal Lean arrays, apply original scalar integral and mark operators and multiply all three Bezout products."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json,re
here=Path(__file__).resolve().parent;S=here.parents[1]/'lean/RKCert/ReviewedNative'
old=json.loads((here.parent/'sdirk-eight-depth-eight-short-head-direct-trilinears/witness.json').read_text())
def blocks(n):
 t=(S/('SDIRK8ShortFace'+n+'.lean')).read_text()
 return {k:body for k,body in re.findall(r'^def (\w+) : (?:Seq|Chart)\n((?:  \|[^\n]*\n)+)',t,re.M)}
def rows(body):
 return {tuple(map(int,ids.split(','))):json.loads(z)for ids,z in re.findall(r'^  \| ([0-9,]+)=>(\[[^\n]+\])',body,re.M)}
def hor(seq,x):return sum(a*x**i for i,a in enumerate(seq))
def eval2(p,g,v):return sum(hor(row,g)*v**j for (j,),row in p.items())
@lru_cache(None)
def read(g,w):
 p=[Q(1)]
 for a in w:
  q=[Q(0)]*(len(p)+1)
  for i,z in enumerate(p):
   if a is None:q[i+1]+=z/(i+1);q[i]-=g*z
   else:q[i+1]+=z;q[i]-=a*z
  p=q
 return 40320*sum(z/(i+1)for i,z in enumerate(p))
def fee(s):return 4*s-(1+2*s-s*s)*(2-s)
def one(g,s,w):return 2*((3*s-2)*read(g,(None,g*(1+s))+w)-fee(s)*read(g,(None,None)+w))
def two(g,s,t,w):return -2*((3*t-2)*one(g,s,w+(1-g-g*t,None))+fee(t)*one(g,s,w+(None,None)))
def vals(g,x,y,long):
 k=0 if long else 1;q=[None,None,None];q[k]=0
 z=[two(g,x,y,(None,None)),two(g,x,y,tuple(q))]
 for l,r in ((0,0),(0,1),(1,0),(1,1),(2,0),(2,1)):
  w=[None]*5
  if r:w[2:4]=[1-g-2*g*y,1-g-g*y]
  if l==1:w[k]=0
  if l==2:w.pop(k)
  z.append(one(g,x,tuple(w)))
 return z
def gate(z):
 d,a,r,s,t,u,v,w=z
 return r*(d*u-a*w)-(d*t-a*v)*s
total=0
for z in old:
 s=z['short'];t=str(s);R={**blocks('Data'+t),**blocks('Witness'+t)}
 W={l:rows(R[l.lower()+t])for l in 'MFHUVW'}
 for l,P in W.items():
  assert P=={(i,):r for i,r in enumerate(z[l])if any(r)}
 raw={}
 for X,Y in (('M','U'),('F','V'),('H','W')):
  for (i,),a in W[X].items():
   for (j,),b in W[Y].items():
    for k,v in enumerate(a):
     for m,h in enumerate(b):
      K=(i+j,k+m);raw[K]=raw.get(K,0)+v*h
 assert {k:v for k,v in raw.items()if v}=={(0,z['gPower']):z['target']}
 for l in (False,True):
  data=rows(R['p'+t+('L'if l else'S')])
  for g in range(-1,8):
   for v in range(-1,9):
    x,y=(v,s)if l else(s,v)
    q=vals(g,x,y,l)
    for j,required in enumerate(q):
     assert eval2({(k,):p for (a,k),p in data.items() if a==j},g,v)==required
     total+=1
    assert two(g,x,y,(None,None,None))==eval2(W['M'],g,v)
    assert gate(q)==eval2(W['H'if l else'F'],g,v)
 print('short',s,': six literal original integer banks match, all three products contract to scale bits',z['target'].bit_length(),'and gamma exponent',z['gPower'])
print(total,'literal five-slot or two-head comparisons on an integer rectangle, including both orientations, origin, negative and both short ratios.')
