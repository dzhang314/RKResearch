"""Lossless transport of the independent reduced polynomials and their Bezout relation to stock Init."""
from pathlib import Path
import json,os
r=Path(__file__).resolve().parent;d=json.loads((r/'receipt.json').read_text());name='SDIRK8DepthEightDoubleFirstLiveNorm';assert d['p']==103;d.pop('p');assert (len(d['F']),len(d['H']))==(73,73) and (73+73)*102**2<10**7 and len(d['U'])<=72 and len(d['V'])<=72
h='''module

public import Init
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightDoubleFirstLiveNorm

def base : Nat := 10000000
def zeros : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % 103 == 0) && zeros k (n / base)
def unit (n : Nat) : Bool := ((n % base) % 103 == 1) && zeros 148 (n / base)
'''
for k in ('F','H','U','V'):
 v=d[k];assert all(0<=x<103 for x in v);h+='def p'+k+' : Nat := '+hex(sum(x*10**(7*i) for i,x in enumerate(v)))+'\n'
h+='theorem strictUnit : unit (pF*pU+pH*pV) = true := by decide\nend RKCert.Portable.SDIRK8DepthEightDoubleFirstLiveNorm\n#print axioms RKCert.Portable.SDIRK8DepthEightDoubleFirstLiveNorm.strictUnit\n';path=r.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if os.environ.get('RK8_EMIT')=='1':path.write_text(h)
else:assert path.read_text()==h
print('lossless base-10^7 receipt transport and coefficientwise no-carry bound checked')
