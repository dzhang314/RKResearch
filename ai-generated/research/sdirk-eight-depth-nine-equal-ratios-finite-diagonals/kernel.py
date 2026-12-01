from pathlib import Path
from flint import nmod_poly as F
import sys,json
R=Path(__file__).resolve().parent;name='SDIRK8DepthNineEqualFinite';dst=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
s='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineEqualFinite

def base : Nat := 1000000000
def zeros (p : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % p == 0) && zeros p k (n / base)

'''
def pack(f):return '0x'+format(sum(10**(9*i)*int(x)for i,x in enumerate(f)),'x')
claims=[]
for dat in json.loads((R/'controls.json').read_text()):
 p=dat['p'];zero=F([],p)
 for w in dat['parts']:
  mu=F(w['factor'],p);idx=str(len(claims));fr='mod'+idx;s+='def '+fr+' : Nat := '+pack(mu)+'\n';a,b,Q,H=[[F(v,p)for v in w[k]]for k in ['az','bz','Q','H']];terms=[]
  for i in range(max(len(a)+len(Q),len(b)+len(H))-1):
   pairs=[(c,x)for m,n in [(a,Q),(b,H)]for j,c in enumerate(m)for k,x in enumerate(n)if j+k==i]
   raw=sum((c*x for c,x in pairs),zero);target=F([1 if i==0 else 0],p);q,r=divmod(raw-target,mu)
   assert r.is_zero()and (len(pairs)+2)*(mu.degree()+1)*(p-1)**2<10**9
   st=' + '.join(pack(c)+' * '+pack(x)for c,x in pairs)+' + '+fr+' * '+pack(-q)+(' + '+str(p-1)if i==0 else '')
   terms.append('zeros '+str(p)+' '+str(2*mu.degree()+2)+' ('+st+')')
  n='branch'+idx;s+='def '+n+' : Bool := '+' &&\n  '.join(terms)+'\n\n';claims.append(n+' = true')
s+='theorem allOrderedFourthPairsSeparated : '+' ∧\n    '.join(claims)+' := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.allOrderedFourthPairsSeparated\n'
if '--emit' in sys.argv:dst.write_text(s)
else:assert dst.read_text()==s
print('all eight complete cubic Bezout identities over the true residual u fields; rank-lost components are included with the original raw carrier')
