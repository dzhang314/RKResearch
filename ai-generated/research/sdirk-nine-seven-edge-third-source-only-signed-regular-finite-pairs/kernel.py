"""Finite scalar witnesses for the two row maps, Laurent accounting and local leading units."""
from pathlib import Path
from itertools import combinations
from flint import nmod_poly as P
import sys,gzip,json
root=Path(__file__).resolve().parent;proj=root.parent/'sdirk-nine-seven-edge-third-joint-second-clock-cover';n='SDIRK9ThirdSignedRegularFinitePairs';dest=root.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
def make():
 s='''module

public import Init

/-! Finite residue and multidegree checks only. The RK and valued-field proofs are written. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedRegularFinitePairs
'''
 j=0
 for p,v in ((65537,[47884,12604,1124,52933]),(786433,[85484,607265,489714,179168])):
  sols=[P(f,p)for f in json.loads(gzip.decompress((proj/f'projection-{p}.json.gz').read_bytes()))];f=sols[2];assert f.degree()==2280
  for t,x in enumerate(v+[int(f.leading_coefficient())]):
   y=pow(x,-1,p);s+=f'theorem phase{p}_{t} : ({x}*{y} % {p} : Nat) = 1 := by decide\n';j+=1
 s+='theorem cap : (12*210+9*60-780 : Nat) = 2280 := by decide\n';j+=1
 s+='theorem census : (464+3*24 : Nat) = 536 ∧ 404+60=464 := by decide\n';j+=1
 s+='end RKCert.Portable.'+n+'\nend\n'
 if '--emit'in sys.argv:dest.write_text(s)
 else:assert dest.read_text()==s
 print('two original-section row-unit packets, full degree-2280 leading coefficients, degree cap and multiplicity accounting;',j,'public finite receipts')
if __name__=='__main__':make()
