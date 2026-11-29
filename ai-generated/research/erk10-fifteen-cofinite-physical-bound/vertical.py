#!/usr/bin/env python3
"""Effective physical vertical sieve using the entire reference algebra; no rational p-place required."""
import argparse,sys,itertools,math,json
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
ap=argparse.ArgumentParser();ap.add_argument('--research',type=Path,default=Path(__file__).resolve().parent.parent)
ap.add_argument('--primes',nargs='*',type=int,default=[167,845287]);ap.add_argument('--exact',action='store_true')
arg=ap.parse_args();research=arg.research
# The height helper accepts a single path and builds polynomial atoms, storing primitive determinant entries.
sys.argv=[sys.argv[0],str(research)]
hns={};exec(compile(Path(__file__).with_name('height.py').read_text(),'height.py','exec'),hns)
defs={i:q for q,i in hns['memo'].items()};targets=sorted(hns['den'])
ys=hns['ys'];C=hns['C']
sys.path.insert(0,str(research/'erk10-fifteen-nonorigin-center'));from tower import Ext
data=json.loads((research/'erk10-fifteen-q2/literal-q2.json').read_text());rels=data['relations']
K=Ext(F,list(map(F,rels['R'])),'r')
def vgen(K,z):
 v=K(0)
 for d in z[::-1]:v=v*K.variable()+d
 return v
G=Ext(K,[vgen(K,list(map(F,k)))for k in rels['g']],'g')
H=Ext(G,[vgen(G,[vgen(K,list(map(F,k)))for k in z])for z in rels['a']],'a')
def flat(K,v):
 if K is F:return [F(v)]
 v=K(v);return [t for i in range(K.degree)for t in flat(K.base,v.x[i]if i<len(v.x)else 0)]
r=H(K.variable());g=H(G.variable());a=H.variable()
bas=[r**i*g**j*a**k for k in range(2)for j in range(2)for i in range(3)]
tbl=[[flat(H,v*w)for w in bas]for v in bas]
# Input coordinates (a,b,c,d,e,f,g,h,R): sum head = -linear coefficient, outer sum = -quadratic.
c,f,d,e=map(F,('-2','-1/9','-1/2','-1/1130'))
clocks=[flat(H,w)for w in [a,-H(H.rel[1])-a,c,d,e,f,g,-r-g-H(K.rel[2]),r]]
td=math.lcm(*(q.denominator for M in tbl for row in M for q in row));assert td>0
out=tuple(tuple(tuple((i,int(u*td))for i,u in enumerate(t)if u)for t in m)for m in tbl)
def flat_json(d):
 if isinstance(d,list):
  for t in d:yield from flat_json(t)
 elif isinstance(d,dict):
  for t in d.values():yield from flat_json(t)
 else:yield F(d)
coeff=[F(1),*(C(x).q for x in ys),*list(flat_json(rels)),*(q for v in clocks for q in v)]
for key in defs.values():
 if key[0]=='add':coeff.append(key[3])
 if key[0]=='det':coeff.extend(q for row in key[1]for q,ms in row)
Lc=math.lcm(td,*(q.denominator for q in coeff))
# Characteristic-zero universal denominator for all scalar polynomial atoms, output scalars and the tower.
print('common rational coefficient-base denominator',Lc,'bit length',Lc.bit_length(),flush=True)
# t=0 integral scaffold: the reference algebra is genuinely the whole specialised tower germ.
# Obtain signed-minor cubic, binary discriminant and first-root Cramer determinant from their actual derivation.
dn={};exec(compile((research/'erk10-fifteen-cofinite-bounds/degree.py').read_text(),'degree.py','exec'),dn)
U,Delta,disc,F3=map(dn.__getitem__,['U','Delta','disc','F3'])
import sympy as S
Y=S.symbols('Y')
def spec0(q):
 return S.Poly.from_dict({(j,):S.Rational(v.numerator,v.denominator)for (i,j),v in q.items()if not i},(Y,),domain=S.QQ)
rhs=[F(spec0(F3).nth(0)),F(spec0(disc).nth(0)),F(spec0(U).resultant(spec0(Delta))),1+(210*c**3-336*c**2+168*c-28)*d]
I0=math.prod(abs(q.numerator)*q.denominator for q in rhs);assert I0>0
print('t=0 scaffold nonzero; bit length of integer nonzero tests',I0.bit_length(),flush=True)
lin=[139**i*76**j*44**k for k in range(2)for j in range(2)for i in range(3)]
# Include the signed normalized bush at the complete characteristic-zero reference point.
bc=list(flat_json(data['normalized_order11_bush_defect']));Lbus=sum(x*y for x,y in zip(bc,lin));assert Lbus and Lbus.numerator*pow(Lbus.denominator,-1,167)%167==104
I0=math.lcm(I0,abs(Lbus.numerator)*Lbus.denominator,*[q.denominator for q in bc])
def audit(p):
 exact=p==0
 if not exact and (p<=13 or (Lc*I0)%p==0):return False
 def norm(v,b=1):
  if not exact:return (tuple(q*pow(b,-1,p)%p for q in v),1)
  if b<0:v=[-x for x in v];b=-b
  g=math.gcd(b,*v);return (tuple(q//g for q in v),b//g)
 z=(tuple([0]*12),1);one=(tuple([1]+[0]*11),1)
 def lift(qs):
  d=math.lcm(*(q.denominator for q in qs));return norm([int(q*d)for q in qs],d)
 vv=[lift(x)for x in clocks]
 def add(x,y):
  if x==z:return y
  if y==z:return x
  (u,d),(v,e)=x,y;l=math.gcd(d,e)
  return norm([a*(e//l)+b*(d//l)for a,b in zip(u,v)],d*(e//l))
 def sc(x,q):
  if not q:return z
  if q==1:return x
  return norm([v*q.numerator for v in x[0]],x[1]*q.denominator)
 def prod(x,y):
  if x==z or y==z:return z
  if x==one:return y
  if y==one:return x
  (u,d),(v,e)=x,y
  if not any(u[1:]):return sc(y,F(u[0],d))
  if not any(v[1:]):return sc(x,F(v[0],e))
  t=[0]*12
  for i,aa in enumerate(u):
   if aa:
    for j,bb in enumerate(v):
     if bb:
      w=aa*bb
      for k,q in out[i][j]:t[k]+=w*q
  return norm(t,d*e*td)
 @lru_cache(None)
 def apow(i,n):
  if n==1:return at(i)
  v=apow(i,n//2);v=prod(v,v)
  return prod(v,at(i))if n%2 else v
 @lru_cache(None)
 def mon(m):
  y=one
  for i,n in m:
   assert n>0;y=prod(y,apow(i,n))
  return y
 def det(zs):
  n=len(zs);dp={0:one}
  for row in zs:
   nxt={}
   for mask,x in dp.items():
    for j,y in enumerate(row):
     if y!=z and not mask>>j&1:
      t=prod(x,y)
      if (mask>>(j+1)).bit_count()%2:t=sc(t,-1)
      m=mask|1<<j;nxt[m]=add(nxt.get(m,z),t)
   dp=nxt
  return dp.get((1<<n)-1,z)
 @lru_cache(None)
 def at(i):
  k=defs[i]
  if k[0]=='z':return vv[k[1]]
  if k[0]=='add':return add(mon(k[1]),sc(mon(k[2]),k[3]))
  assert k[0]=='det'
  return det([[sc(mon(m),q)if q else z for q,m in row]for row in k[1]])
 vals=[]
 for i in targets:
  x=at(i);u=sum(a*b for a,b in zip(x[0],lin))
  if not exact:
   if not u%p:return False
  else:
   q=F(u,x[1]);assert q;vals.append(q)
 if exact:
  D=math.lcm(I0,Lc,*(abs(q.numerator)*q.denominator for q in vals))
  print('exact physical excluded integer bit length',D.bit_length(),flush=True)
  from hashlib import sha256
  print('unsigned big-endian SHA256',sha256(D.to_bytes((D.bit_length()+7)//8,'big')).hexdigest(),flush=True)
  Path(__file__).with_name('physical-vertical.hex').write_text(format(D,'x')+'\n')
 return True
for p in arg.primes:
 assert p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
 print('explicit physical-good test',p,audit(p),flush=True)
if arg.exact:assert audit(0)
