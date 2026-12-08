#!/usr/bin/env python3
"""Exact characteristic-zero vertical row guard, by truncated V jets.

The coefficient ring is Z[U]/(U^2-2U-1)[g]. Every coefficient is an exact
integer pair. We compute the same raw-R homogeneous deck and all four
divided rows, with NO g, V, or beta divisions. At c=0,1,2 the corresponding
truncation t^(3,2,1) of V=c+t must be identically zero coefficientwise.

Signed packed polynomial multiplication uses an independently valid l1
bound; no modular arithmetic or sample inference enters the zero check.
"""
import sys,time,hashlib,json,resource
from pathlib import Path
from itertools import combinations,permutations
from math import factorial
start=time.monotonic()
def sha(x):return hashlib.sha256(x).hexdigest()
if 'support_source' not in globals():support_source=Path(__file__).with_name('singular-r-support.py').read_text()
if 'minor_source' not in globals():minor_source=Path(__file__).with_name('small-minor-bidegree.py').read_text()
assert sha(support_source.encode())=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
assert sha(minor_source.encode())=='6e67a60a1bb2a388d889d0e5532a87f9d887b73a11eb7654bc60c09e964dc924'
calls=0;maxwidth=0;maxlen=0
def trim(a):
 a=list(a)
 while a and a[-1]==0:a.pop()
 return tuple(a)
def padd(a,b):return trim([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
def pneg(a):return tuple(-x for x in a)
def psub(a,b):return padd(a,pneg(b))
def pscale(a,k):return trim([k*x for x in a])if k else ()
def naive(a,b):
 if not a or not b:return ()
 out=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return trim(out)
def pmul(a,b):
 global calls,maxwidth,maxlen
 if not a or not b:return ()
 if len(a)==1:return pscale(b,a[0])
 if len(b)==1:return pscale(a,b[0])
 if len(a)*len(b)<180:return naive(a,b)
 # Every exact integer product coefficient has absolute value
 # at most ||a||_1 ||b||_1, strictly below half the radix.
 bound=sum(map(abs,a))*sum(map(abs,b));w=bound.bit_length()+2;base=1<<w;half=base>>1
 assert bound<half
 def packed(f):
  z=0
  for x in reversed(f):z=(z<<w)+x
  return z
 z=packed(a)*packed(b);n=len(a)+len(b)-1;out=[]
 for _ in range(n):
  x=((z+half)&(base-1))-half
  assert abs(x)<=bound
  out.append(x);z=(z-x)>>w
 assert z==0
 calls+=1;maxwidth=max(maxwidth,w);maxlen=max(maxlen,n)
 # Independent verification for a fixed initial sample of products.
 if calls<12:assert trim(out)==naive(a,b)
 return trim(out)
ZERO=((),());ONE=((1,),())
def qadd(a,b):return (padd(a[0],b[0]),padd(a[1],b[1]))
def qneg(a):return (pneg(a[0]),pneg(a[1]))
def qsub(a,b):return qadd(a,qneg(b))
def qscale(a,k):return (pscale(a[0],k),pscale(a[1],k))
def qmul(a,b):
 ac=pmul(a[0],b[0]);bd=pmul(a[1],b[1]);cross=psub(psub(pmul(padd(*a),padd(*b)),ac),bd)
 return (padd(ac,bd),padd(cross,pscale(bd,2)))
def qlive(a):return bool(a[0]or a[1])
class J:
 __slots__=('a',)
 def __init__(self,x=0):
  if isinstance(x,int):x=[(trim([x]),())]
  elif isinstance(x,J):x=x.a
  self.a=tuple(x[:CAP])+tuple([ZERO]*max(0,CAP-len(x)))
 @staticmethod
 def co(x):return x if isinstance(x,J)else J(x)
 def __bool__(x):return any(qlive(a)for a in x.a)
 def __eq__(x,y):return x.a==J.co(y).a
 def __neg__(x):return J([qneg(a)for a in x.a])
 def __add__(x,y):return J([qadd(a,b)for a,b in zip(x.a,J.co(y).a)])
 __radd__=__add__
 def __sub__(x,y):return x+-J.co(y)
 def __rsub__(x,y):return J.co(y)+-x
 def __mul__(x,y):
  if isinstance(y,int):return J([qscale(a,y)for a in x.a])
  y=J.co(y);out=[ZERO]*CAP
  for i,a in enumerate(x.a):
   if not qlive(a):continue
   for j,b in enumerate(y.a[:CAP-i]):
    if qlive(b):out[i+j]=qadd(out[i+j],qmul(a,b))
  return J(out)
 __rmul__=__mul__
 def __pow__(a,n):
  z=J(1)
  while n:
   if n&1:z=z*a
   n>>=1
   if n:a=a*a
  return z
 def serial(x):return [[list(a),list(b)]for a,b in x.a]
 def size(x):return (max((len(a)-1 for b in x.a for a in b),default=-1),
   max((abs(z).bit_length()for b in x.a for a in b for z in a),default=0))
 def evalg(x,g):
  def pe(a):
   z=0
   for c in a[::-1]:z=z*g+c
   return (()if z==0 else (z,))
  return J([(pe(a),pe(b))for a,b in x.a])
# Take only the already pinned exterior formulas, not their modular
# ring backend, factor extraction, or resultant computation.
rstart=support_source.index('pairs=list(combinations(range(4),2))')
rend=support_source.index('\nraw=cofs();')
rawdefs=support_source[rstart:rend]
mstart=minor_source.index('pairs=list(combinations(range(4),2))')
mend=minor_source.index('# R/g² exact modular deflation')
mdefs=minor_source[mstart:mend]
dstart=minor_source.index('r0,r1,r2,r3=R0')
dend=minor_source.index('pp=[strip(x)for x in rawpairs]')
deckdefs=minor_source[dstart:dend]
wstart=minor_source.index('# Homogeneous nodal read')
wend=minor_source.index('\ndef det3(A):')
rowdefs=minor_source[wstart:wend]
old=" rr,ro=strip(row);rows.append(rr);rowOrders.append(ro)\n show('row '+str(i)+' stripped '+str(ro),rr)"
assert rowdefs.count(old)==1
rowdefs=rowdefs.replace(old," rows.append(row)")
def graph(g,u,v):
 ns=dict(B=J,g=g,u=u,v=v,combinations=combinations,permutations=permutations,
  factorial=factorial,show=lambda *args:None)
 exec(compile(rawdefs,'pinned-raw-exterior','exec'),ns);R0=ns['cofs']()
 exec(compile(mdefs,'pinned-word-forms','exec'),ns);ns['R0']=R0
 exec(compile(deckdefs,'pinned-raw-deck','exec'),ns)
 ns['ls']=ns['rawpairs']
 exec(compile(rowdefs,'pinned-homogeneous-four-rows','exec'),ns)
 return dict(raw=R0,q=ns['q'],middle=[ns['m4'],ns['m5']],rho=ns['rho'],deck=ns['ls'],rows=ns['rows'])
def values(d):
 return [*d['raw'],*d['q'],*d['middle'][0],*d['middle'][1],*d['rho'],
  *[x for w in d['deck']for x in w],*[x for row in d['rows']for x in row]]
records=[]
for center,CAP in [(0,3),(1,2),(2,1)]:
 g=J([((0,1),())]);u=J([((),(1,))]);v=J(center)+J([ZERO,ONE])
 assert u*u==2*u+1
 d=graph(g,u,v);vs=values(d)
 # Recheck the entire exact arithmetic graph at two scalar g values.
 for x in (1,-2):
  scalar=graph(J(x),u,v)
  assert all(a.evalg(x)==b for a,b in zip(vs,values(scalar)))
 rows=d['rows'];assert len(rows)==4 and all(len(x)==3 for x in rows)
 zeros=[[[not qlive(a)for a in z.a]for z in row]for row in rows]
 h=sha(json.dumps([a.serial()for a in vs],separators=(',',':')).encode())
 rec=dict(center=center,cap=CAP,intermediateDigest=h,zeroCoefficients=zeros,
  maxGdegree=max(a.size()[0]for a in vs),maxIntegerBits=max(a.size()[1]for a in vs),
  residuals=[[z.serial()for z in row]for row in rows])
 records.append(rec)
 paid=sum(sum(all(q)for q in row)for row in zeros)
 print('center',center,'cap',CAP,'exact jet entries zero',paid,'of12',
  'max g degree',rec['maxGdegree'],'max integer bits',rec['maxIntegerBits'],
  'checkpoint',h,'elapsed',round(time.monotonic()-start,3),flush=True)
 if paid!=12:
  for i,row in enumerate(rows):
   for j,z in enumerate(row):
    if z:
     first=next((t,k,m,c)for t,q in enumerate(z.a)for k,a in enumerate(q)for m,c in enumerate(a)if c)
     print('NONZERO',i,j,'size',z.size(),'first (t,U,g,value)',first,flush=True)
b=json.dumps(dict(relation='U^2=2U+1',charts=records),sort_keys=True,separators=(',',':')).encode()
ok=all(all(all(all(q)for q in row)for row in r['zeroCoefficients'])for r in records)
print('EXACT CHARACTERISTIC-ZERO V GUARD',ok,'receipt',sha(b),'bytes',len(b),
 'packedProducts',calls,'maxRadixBits',maxwidth,'maxProductLength',maxlen,
 'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
assert ok
