"""Regenerate the historical unsharded highest-product size check. No source in the theorem imports it."""
import argparse,hashlib,sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'sdirk-eight-depth-seven-d7-signed-zero-four-moments-native'))
from four_field_circuit import archive,section,end
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--emit',type=Path,required=True);a=p.parse_args()
C,row,de=archive(a.repo,a.repo/'ai-generated/lean/RKCert/ReviewedNative',28,False)
C.ns+='Pilot';C.prefix+='Pilot';a.emit.mkdir(parents=True,exist_ok=True);assert not any(a.emit.iterdir())
A,B,U,V=[C.stored('hi'+j,de(row[j][-1])) for j in ('A','B','U','V')]
C.pay('top',A*U+B*V,C.integer(0))
assert C.stats==[(13534,27,'top')]
# The pilot predates the general subtraction simp entry, and contains no subtraction.
C.items=[s.replace(',minus_val,',',') for s in C.items]
d=C.prefix+'Data';b=C.prefix+'Page000';intro=section(['SDIRK8FourMomentPhysicalAdapter','QuadraticPackedAlignedSum'],C.ns)
C.put(a.emit,d,intro+f'abbrev cs : Case:={C.case}\nabbrev lawC : Law:=law cs\n\n'+'\n'.join(C.decls.values())+end(C.ns))
C.put(a.emit,b,section([d],C.ns)+'\n'.join(C.items)+end(C.ns))
for n,h,sz in [(d,'f9e6df8a2eae3a6aed3eb56b0515cf965d1ed4d9fb4c785a3236dbc99fb8b24b',233850),(b,'12c3d14cf0f243cb66fe43804e623d1be8dd8ee668b89d581191ad59fd968bcc',1025)]:
 dest=a.emit/(n+'.lean');assert hashlib.sha256(dest.read_bytes()).hexdigest()==h and dest.stat().st_size==sz
 print(n,sz,h)
print('signed-live degree-28 top A3*U2+B3*V2=0: 13534 radix bits, 27 quotient slots')
