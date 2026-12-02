"""Generate small, source-pinned norm-unit receipts from the independently recomputed true finite minors."""
from pathlib import Path
import sys
def material(n,what,groups):
 s='module\n\npublic import Init\n\n/-! Concrete finite determinant norms; no stage-count theorem is asserted by this module. -/\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n'
 s+='def units (p : Nat) (v : List (Nat × Nat)) : Bool := v.all (fun t => (t.1*t.2)%p == 1)\n'
 for j,(p,vs)in enumerate(groups):
  assert vs and all(0<v<p for v in vs);pairs=', '.join(f'({x},{pow(x,-1,p)})'for x in vs)
  s+=f'theorem {what}{j} : units {p} [{pairs}] = true := by decide\n'
 s+='end RKCert.Portable.'+n+'\nend\n';dst=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(n+'.lean')
 if '--emit'in sys.argv:dst.write_text(s)
 else:assert dst.read_text()==s
 print('finite norm-unit groups',len(groups),'individual residue minors',sum(len(v)for p,v in groups))
