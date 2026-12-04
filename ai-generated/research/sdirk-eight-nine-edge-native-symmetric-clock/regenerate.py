"""Regenerate the nineteen complete data blocks and all 36 regular sample
receipts from the physically reconstructed, independently matched integer tensor."""
import os,subprocess,sys,tempfile,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
r=Path(os.environ.get('RK_RESEARCH_DIR',here.parent))
literal=Path(os.environ.get('RK_NATIVE_DIR',r.parent/'lean/RKCert/ReviewedNative'))
checked=here.parents[1]/'lean/RKCert/ReviewedNative'
n='SDIRK8ValuationClock'
with tempfile.TemporaryDirectory() as td:
 d=Path(td)
 env={**os.environ,'RK_RESEARCH_DIR':str(r),'PYTHONPATH':os.pathsep.join([os.environ.get('RK_SYMMETRIC_SOURCE',str(r/'sdirk-eight-valuation-symmetric-clock-polynomial')),os.environ.get('PYTHONPATH','')])}
 for args in ([here/'data.py',d,literal],[here/'finite.py',d]):
  proc=subprocess.run([sys.executable,'-B',*args],env=env,text=True,stdout=subprocess.PIPE,check=True)
 data=[n+f'P{k:02d}' for k in range(19)]
 (d/(n+'Tensor.lean')).write_text('module\n\npublic import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor\n'+''.join('public import RKCert.ReviewedNative.'+s+'\n'for s in data)+"""
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
open IntegerPolyRootReplay

def coefficients : List (List ZP) :=
  ["""+','.join('q'+str(k)for k in range(19))+"""]

end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
""")
 h=hashlib.sha256();files=sorted(d.glob('*.lean'));assert len(files)==58
 for f in files:
  assert f.read_bytes()==(checked/f.name).read_bytes(),f.name
  h.update((f.name+' '+hashlib.sha256(f.read_bytes()).hexdigest()+'\n').encode())
 print('All 19 coefficient blocks, the single-block pilot, the tensor list, 36 generated integer gates, and their universal collector match exactly.')
 print('58 regenerated source files, ordered name-and-content fingerprint',h.hexdigest())
