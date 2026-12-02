from pathlib import Path
import certify,sys
name='SDIRK9ThirdSourceOnlySum';dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
s='''module

public import Init

/-! Original-field nonzero tests specialize to these two complete-place guards. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSourceOnlySum
def det2 (p a b c d : Nat) : Nat := (a*d%p+p-b*c%p)%p
'''
for p,m,a,b,d in certify.run(False):
 s+=f'theorem marker{p} : ({m} : Nat) % {p} ≠ 0 := by decide\ntheorem mobius{p} : det2 {p} {a[0]} {a[1]} {b[0]} {b[1]} = {d} := by decide\ntheorem slopes{p} : ({d} : Nat) % {p} ≠ 0 := by decide\n'
s+='end RKCert.Portable.'+name+'\nend\n'
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('two two-marker units and two full nonzero affine determinants at the complete coefficient-field places')
