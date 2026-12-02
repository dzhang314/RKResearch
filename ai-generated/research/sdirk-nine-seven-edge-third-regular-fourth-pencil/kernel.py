"""Finite arithmetic receipts only; the original rational pencil is checked by certify.py."""
from pathlib import Path
from direct import run
import sys
n='SDIRK9ThirdRegularFourthPencil'
def gen():
 s='module\n\npublic import Init\n\n/-! Two finite literal specialization controls for the original-field fourth pencil. -/\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n'
 for p,q in ((151,24),(383,278)):
  gl,sg,pg,rs,ms=run(p,q,printed=False);a,b=rs
  s+=f'theorem roots{p} : ({a}+{b})%{p} = {sg} ∧ ({a}*{b})%{p} = {pg} ∧ ({gl}*{pow(gl,-1,p)})%{p} = 1 := by decide\n'
  s+=f'theorem minors{p} : '+(' ∧ '.join(f'({j}*{pow(j,-1,p)})%{p} = 1'for j in ms))+' := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n';dst=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if '--emit'in sys.argv:dst.write_text(s)
 else:assert dst.read_text()==s
 print('four finite specialization receipts: two factored Klein quadratics/leading units, all eight literal four-row minor units')
if __name__=='__main__':gen()
