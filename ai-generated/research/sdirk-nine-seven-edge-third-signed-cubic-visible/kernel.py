"""Portable checks of the reconstructed proof-place root, units, and evaluated Gram."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK9ThirdSignedCubicVisible.lean'
s='''module

public import Init

/-! Small arithmetic controls for the two complete residue reconstructions.
The signed-vector identity and the original-field contradiction are source proofs. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedCubicVisible
'''
for pr,q,z,sc,k0,lc,gr in [(233,85,189,14,174,123,69),(65537,3669,46397,7006,52534,24271,53314)]:
 s+=f'theorem marked{pr} : (({z} : Nat)^3 + 3*{z} + 4)%{pr} = (6*{z}^2)%{pr} := by decide\n'
 s+=f'theorem simple{pr} : ((3*{z}^2+3 : Nat)%{pr} != (12*{z})%{pr}) = true := by decide\n'
 s+=f'theorem guards{pr} : (({lc}*{k0}*{gr} : Nat)%{pr} != 0) = true := by decide\n'
 t=(7*q)%pr
 s+=f'theorem second{pr} : ((({sc}+{pr}-{t} : Nat)%{pr} != {t}) && ({t} != (3*{q})%{pr})) = true := by decide\n'
s+='end RKCert.Portable.SDIRK9ThirdSignedCubicVisible\nend\n'
if '--emit' in sys.argv:p.write_text(s)
else:assert p.read_text()==s
print('eight portable modulus receipts: two complete marked L3 roots and derivative units, normalized fourth and Gram nonzeros, and separated forced seconds')
