"""Lossless portable polynomial coefficient checks for both square norms on every proof-place factor."""
from pathlib import Path
from flint import nmod_poly as F
import json,sys
R=Path(__file__).resolve().parent;name='SDIRK8DepthNineSourceRankLossImpossible';target=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
src='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineSourceRankLossImpossible

def base : Nat := 1000000000
def zeros (p : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % p == 0) && zeros p k (n / base)

'''
def pack(h):return '0x'+format(sum(10**(9*i)*int(a)for i,a in enumerate(h)),'x')
parts=[]
cells=json.loads((R/'controls.json').read_text()); big=next(x for x in cells if x['mask']=='S'); cases=[dict(p=w['p'],parts=[a for r in w['parts']for a in r.get('parts',[])])for w in big['places']]
for case in cases:
 p=case['p']
 for j,r in enumerate(case['parts']):
  f=F(r['factor'],p);cs=[F(v,p)for v in r['clocks']][1:];b=[F(v,p)for v in r['weights']][1:];n=[F(v,p)for v in r['source']][1:];t=[F(v,p)for v in r['times']][1:];m=[(x*y)%f for x,y in zip(cs,t)];nr=[F(v,p)for v in r['norms']];z=F([],p);ctr=str(len(parts));eq=[]
  def defv(k,a):
   global src
   nn='q'+ctr+k;src+='def '+nn+' : Nat := '+pack(a)+'\n';return nn
  fm=defv('f',f)
  def decl(k,ar):return [defv(k+str(i),x)for i,x in enumerate(ar)]
  bc,nc,tc,mc,cc=map(lambda t:decl(*t),zip(['b','s','t','m','c'],[b,n,t,m,cs]))
  def check(terms,want):
   val=sum((a*b for _,a,_,b in terms),z)-want;q,rem=divmod(val,f);assert rem.is_zero()
   assert (len(terms)+2)*(f.degree()+1)*(p-1)**2<10**9 and want.degree()<f.degree()
   st=' + '.join(a+' * '+c for a,_,c,_ in terms)+' + '+fm+' * '+pack(-q)+' + '+pack(-want)
   return 'zeros '+str(p)+' '+str(2*f.degree()+2)+' ('+st+')'
  for i in range(9):
   eq.append(check([(bc[i],b[i],nc[i],n[i])],t[i]));eq.append(check([(cc[i],cs[i],tc[i],t[i])],m[i]))
  for (tc0,t0),w in zip([(tc,t),(mc,m)],nr):
   eq.append(check([(x,a,y,b) for x,a,y,b in zip(tc0,t0,nc,n)],w));eq.append('('+pack(w)+' != 0)')
  cn='site'+ctr;src+='def '+cn+' : Bool := '+' &&\n  '.join(eq)+'\n\n';parts.append(cn+' = true')
src+='theorem allSourceColumnNorms : '+' ∧\n    '.join(parts)+' := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.allSourceColumnNorms\n'
if '--emit' in sys.argv:target.write_text(src)
else:assert target.read_text()==src
print('exact transport of 27 weight-times-tap and 27 clock-times-weighted-tap products plus six nonzero source-square residuals on all three ordered fourth factors')
