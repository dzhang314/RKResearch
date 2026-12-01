"""Literal integer convolution in small exact blocks, not hashes or point evaluations."""
from pathlib import Path
from flint import nmod_poly as F
import json,sys
R=Path(__file__).resolve().parent;name='SDIRK8DepthNineEqualOtherScales';dest=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean');base=10**12;bs=32
s='''module

public import Init

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineEqualOtherScales

def base : Nat := 1000000000000
def radix : Nat := base ^ 32
def zeros (p : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % p == 0) && zeros p k (n / base)

'''
def pack(cs):return '0x'+format(sum(base**i*int(c)for i,c in enumerate(cs)),'x')
def inc(x):
 global s
 s+=x
def defv(n,val):inc('def '+n+' : Nat := '+val+'\n');return n
def blocks(poly,n):
 return [defv(n+'_'+str(i//bs),pack(list(poly)[i:i+bs]))for i in range(0,len(poly),bs)]
bits=[]
for t,w in enumerate(json.loads((R/'controls.json').read_text())['places']):
 p=w['p'];D=F(w['mu'],p);assert D.degree()>200;polyD=blocks(D,'d'+str(t))
 for j,res in enumerate([w['unit']]):
  f=F(res,p);one,a,h=D.xgcd(f);assert one.is_one()and D*a+f*h==one and list(map(int,a))==w['A'] and list(map(int,h))==w['B']
  idx=str(t)+str(j);A=blocks(a,'a'+idx);V=blocks(f,'r'+idx);H=blocks(h,'h'+idx);nn=len(polyD)+len(A)-1;nm=len(V)+len(H)-1;N=max(nn,nm)
  assert 4*max(len(polyD),len(A),len(V),len(H))*bs*(p-1)**2+p<base
  prev='0';groups=[]
  for k in range(N+1):
   terms=[a+' * '+b for X,Y in [(polyD,A),(V,H)]for i,a in enumerate(X)for j,b in enumerate(Y)if i+j==k]
   fl=defv('s'+idx+'_'+str(k),' + '.join(terms)if terms else '0')
   # Subtract the exact target 1 in F_p, as a positive constant digit p-1.
   tail=' + '+str(p-1)if k==0 else '';fn='b'+idx+'_'+str(k);inc('def '+fn+' : Bool := zeros '+str(p)+' 32 (('+fl+' + '+prev+' / radix'+tail+') % radix)\n');groups.append(fn);prev=fl
  ba='case'+idx;inc('def '+ba+' : Bool := '+' && '.join(groups)+'\n\n');bits.append(ba+' = true')
inc('theorem allStrictParityMasksSeparated : '+' ∧\n    '.join(bits)+' := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.allStrictParityMasksSeparated\n')
if '--emit' in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('lossless blocked coefficient check of both strict parity-norm / six-mask product Bezout identities')
