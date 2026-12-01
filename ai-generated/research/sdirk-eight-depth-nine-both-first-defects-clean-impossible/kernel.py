from pathlib import Path
from flint import nmod_poly as F
import json,sys
R=Path(__file__).resolve().parent;name='SDIRK8DepthNineBothFirstClean';src=R.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
s='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineBothFirstClean

def zeros (p : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % 1000000000) % p == 0) && zeros p k (n / 1000000000)

'''
pack=lambda q:'0x'+format(sum(10**(9*i)*int(c)for i,c in enumerate(q)),'x')
bits=[]
for d in json.loads((R/'controls.json').read_text()):
 for w in d['places']:
  p=w['p'];U=F(w['mu'],p);v=F([1],p);one=F([1],p);k='p'+str(len(bits));s+='def '+k+' : Nat := '+pack(U)+'\n';terms=[]
  assert 4*(U.degree()+2)*(p-1)**2<10**9 and U.degree()==len(d['P'])-1
  for row in w['parts'].values():
   A=F(row,p);q,r=divmod(v*A,U)
   terms.append('zeros '+str(p)+' '+str(2*U.degree()+2)+' ('+pack(v)+' * '+pack(A)+' + '+k+' * '+pack(-q)+' + '+pack(-r)+')');v=r
  assert list(map(int,v))==w['prod'];a,b=F(w['a'],p),F(w['b'],p);assert a*v+b*U==one
  terms.append('zeros '+str(p)+' '+str(2*U.degree()+2)+' ('+pack(a)+' * '+pack(v)+' + '+pack(b)+' * '+k+' + '+str(p-1)+')')
  n='branch'+str(len(bits));s+='def '+n+' : Bool := '+' &&\n  '.join(terms)+'\n';bits.append(n+' = true')
s+='\ntheorem everyMaskProductIsAUnit : '+' ∧\n    '.join(bits)+' := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.everyMaskProductIsAUnit\n'
if '--emit' in sys.argv:src.write_text(s)
else:assert src.read_text()==s
print('all forty-two additional-clock and calibration residues multiplied in their full diagonal quotients; six explicit unit inverses verified without compressed hashes')
