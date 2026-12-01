from pathlib import Path
import json,os
r=Path(__file__).resolve().parent;w=json.loads((r/'residue.json').read_text());n='SDIRK8DepthEightFiniteDiagonals';h='''module

public import Init
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthEightFiniteDiagonals

def base : Nat := 1000000000
def zeros : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => ((n % base) % 1009 == 0) && zeros k (n / base)
def unit (n : Nat) : Bool := ((n % base) % 1009 == 1) && zeros 486 (n / base)
'''
def pack(a):return sum(z*1000000000**i for i,z in enumerate(a))
for s,d in sorted(w.items()):
 assert len(d['front'])==127 and len(d['centralNorm'])==361 and len(d['bezoutFront'])<=360 and len(d['bezoutNorm'])<=126
 assert all(0<=z<1009 for v in d.values() for z in v)
 # largest digit of the sum of both raw products is bounded by (127+126)*1008².
 assert (127+126)*1008**2 < 1000000000
 for k,v in sorted(d.items()):h+='def '+k+s+' : Nat := '+hex(pack(v))+'\n'
 h+=f'theorem normUnit{s} : unit (front{s}*bezoutFront{s}+centralNorm{s}*bezoutNorm{s}) = true := by decide\n'
h+='end RKCert.Portable.SDIRK8DepthEightFiniteDiagonals\n';f=r.parents[1]/'lean'/'RKCert'/'ReviewedNative'/(n+'.lean')
if os.environ.get('RK8_EMIT')=='1':f.write_text(h)
else:assert f.read_text()==h
