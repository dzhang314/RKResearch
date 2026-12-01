from pathlib import Path
from flint import nmod_poly as P
import sys,json
R=Path(__file__).resolve().parent;n='SDIRK8DepthEightThreeFiveRatioFaces';F=R.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
h='''module

public import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightThreeFiveRatioFaces

def base : Nat := 1000000000
def zeros : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % 1013 == 0) && zeros k (n / base)
def unit (k n : Nat) : Bool := ((n % base) % 1013 == 1) && zeros k (n / base)
'''
checks=[]
for i,q in enumerate(json.loads((R/'controls.json').read_text())):
 assert q['p']==1013;p=q['p'];a=P(q['a'],p);b=P(q['b'],p);d,s,t=a.xgcd(b);assert d.is_one() and a*s+b*t==1 and (len(a)+len(b))*(p-1)**2<10**9
 for l,poly in zip('abst',[a,b,s,t]):h+='def '+l+str(i)+' : Nat := '+hex(sum(int(k)*10**(9*j) for j,k in enumerate(poly)))+'\n'
 checks.append('unit '+str(max(a.degree()+s.degree(),b.degree()+t.degree()))+' (a'+str(i)+'*s'+str(i)+'+b'+str(i)+'*t'+str(i)+') = true')
h+='\ntheorem nonverticalHeadControls : '+' ∧\n    '.join(checks)+' := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.nonverticalHeadControls\n'
if '--emit' in sys.argv:F.write_text(h)
else:assert F.read_text()==h
print('four strict original coprime control pairs transported losslessly to stock; no base-10^9 carries')
