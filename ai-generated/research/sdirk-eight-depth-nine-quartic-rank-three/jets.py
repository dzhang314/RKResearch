"""Second rational Newton audit via formal derivative jets evaluated in each original residue number field."""
from flint import fmpq_poly as Q,fmpz_poly as Z
from fractions import Fraction as Fr
from math import prod
def moment(f,s,inf):
 by={};flat={}
 for(i,j),v in f.to_dict().items():
  i=int(i)*(-1 if inf else 1);j=int(j);e=i+s*j
  by.setdefault(e,{})[j]=v
 lo=min(by)
 for e,a in by.items():flat[e-lo]=Z([a.get(j,0)for j in range(max(a)+1)])
 return lo,flat
def stripped(p):return Z(list(p)[next(i for i,c in enumerate(p)if c):])
def jets(f,t,h,cap=30):
 q=Q(h);a={}
 for i,p in f.items():
  if i>cap:continue
  z=Q(p)
  for j in range(min(p.degree(),int((cap-i)//t))+1):
   k=i+t*j
   if k not in a:a[k]={}
   a[k][j]=a[k].get(j,Q([]))+(z%q);z=z.derivative()/(j+1)
 for i in sorted(a):
  ns=[k for k,n in a[i].items()if n]
  if ns:return i,[a[i].get(j,Q([]))for j in range(min(ns),max(ns)+1)]
 raise AssertionError('proved jet window too short')
def coprime(a,b,h):
 def trim(a):
  while a and a[-1].is_zero():a.pop()
  return a
 h=Q(h);a=trim(a[:]);b=trim(b[:])
 while b:
  while len(a)>=len(b):
   m=len(a)-len(b);c=a[-1];a=[(t*b[-1])%h for t in a]
   for i,v in enumerate(b):a[m+i]=(a[m+i]-c*v)%h
   trim(a)
  a,b=b,a
 return len(a)==1
def verify(M,W):
 table=[{( -3,4):[(1,6,6)],(-4,1):[(Fr(1,2),2,9),(1,1,12)],(-8,3):[(Fr(1,2),2,3),(1,1,6)],(-19,24,-9,1):[(Fr(1,2),2,3),(1,1,6)]},{(-2,1,4):[(1,1,12)],(2,1,-8,2):[(1,1,12)],(1,1):[(1,2,12),(2,1,12)]}]
 for inf,slopes in enumerate(((-1,0),(0,1))):
  lc=[int(i)*(-1 if inf else 1)for i,j in M.to_dict()if j==28];total=min(lc)*144;seen={};allroots=0
  for s in slopes:
   mf,mi=moment(M,s,inf);wf,wi=moment(W,s,inf);h0,w0=map(stripped,(mi[0],wi[0]));n=h0.degree();allroots+=n;total+=n*wf
   for h,m in h0.factor()[1]:
    if not(w0%h).is_zero():continue
    hh=tuple(map(int,h));seen[hh]=1;splits=table[inf][hh];assert sum(n for t,n,w in splits)==m
    for t,n,w in splits:
     t=Fr(t);_,a=jets(mi,t,h);wc,b=jets(wi,t,h);assert len(a)-1==n and wc==w and coprime(a,b,h);total+=wc*n*h.degree()
  assert set(seen)==set(table[inf]) and allroots==28 and total==(-16188 if inf else 618)
  print('independent original Taylor/derivative initial forms at',('zero','infinity')[inf],': full 28 roots; resultant order',total,flush=True)
