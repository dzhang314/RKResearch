"""Four explicit normalization and nonzero-residue integer checks."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent;n='SDIRK9ThirdSignedZeroSinkMatches';dest=p.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s='''module

public import Init

/-! Small residue receipts for the signed-zero sink triple; not the RK transfer. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedZeroSinkMatches
def valid (p a s y m d z : Nat) : Bool :=
  (a+s*y)%p == 0 && (d*z)%p == m && s%p != 0 && d%p != 0 && m%p != 0
'''
rows=[[233,162,125,118,95,108,167],[1009,282,463,566,174,684,965],[65537,36796,48024,15027,21944,34839,24858],[786433,347674,601496,38159,223168,679732,755593]]
for j,(p0,a,t,y,m,d,z)in enumerate(rows):
 assert (a+t*y)%p0==0 and (d*z)%p0==m and t*d*m%p0
 s+='theorem residue'+str(j)+' : valid '+' '.join(map(str,(p0,a,t,y,m,d,z)))+' = true := by decide\n'
s+='end RKCert.Portable.'+n+'\nend\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('four finite modular receipts: affine mate, individual cardinal normalization and nonzero')
