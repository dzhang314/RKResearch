from pathlib import Path
from flint import nmod_poly as F
import json,sys
R=Path(__file__).resolve().parent;name='SDIRK8DepthNineRatioCurve';target=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
src='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineRatioCurve

def base : Nat := 1000000000
def zeros : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % 1009 == 0) && zeros k (n / base)

'''
items=[];i=0
def pack(h):return '0x'+format(sum(10**(9*j)*int(c)for j,c in enumerate(h)),'x')
def fl(x):return '['+', '.join(x)+']'
for z in json.loads((R/'controls.json').read_text())['data']:
 for r in z['parts']:
  p=z['p'];d=F(r['factor'],p);w=[F(h,p)for h in r['left']];cs=[[F(h,p)for h in row]for row in r['cols']];quot=[];rem=[]
  for cc in cs:
   v=sum((a*b for a,b in zip(w,cc)),F([0],p));a,b=divmod(v,d);quot.append(-a);rem.append(-b)
  assert all(s.is_zero()for s in rem[:-1])and not rem[-1].is_zero() and (6*d.degree()+2)*(p-1)**2<10**9
  for j,k in enumerate(w):src+='def w'+str(i)+'_'+str(j)+' : Nat := '+pack(k)+'\n'
  terms=[]
  for j,c in enumerate(cs):
   val=' + '.join('w'+str(i)+'_'+str(k)+' * '+pack(x)for k,x in enumerate(c))+' + '+pack(d)+' * '+pack(quot[j])+' + '+pack(rem[j])
   terms.append('zeros '+str(2*d.degree()+1)+' ('+val+')')
  terms+=['('+pack(rem[-1])+' != 0)']
  src+='def case'+str(i)+' : Bool := '+' &&\n  '.join(terms)+'\n'
  items.append('case'+str(i)+' = true');i+=1
src+='\ntheorem allPhysicalAxisMinors : '+' ∧\n    '.join(items)+' := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.allPhysicalAxisMinors\n'
if '--emit' in sys.argv:target.write_text(src)
else:assert target.read_text()==src
print('complete lossless original 1009 quotient-ring dot products for four components; carry bound <10^9 throughout')
