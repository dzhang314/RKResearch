from pathlib import Path
import sys
name='SDIRK9FourthProductCover'; dest=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'/(name+'.lean')
src='''module

public import Init

/-! Finite endpoint/multiplicity gates, not the physical RK or valued-field theorem. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9FourthProductCover
def unitList (p : Nat) (xs : List Nat) : Bool := xs.all (fun v => v % p != 0)
theorem root191 : (149+74*78)%191=0 := by decide
theorem root233 : (226+209*223)%233=0 := by decide
theorem top191 : unitList 191 [74,12,170,12,102,31,22]=true := by decide
theorem top233 : unitList 233 [209,160,208,97,70,32,94]=true := by decide
theorem zDegree : 4*8+4*10=72 := by decide
theorem productDegree : 4*4+4*4=32 := by decide
theorem gross : 2*72*32=4608 := by decide
theorem crossPairs : 32*32=1024 := by decide
theorem sharp : 3584+1024=4608 := by decide
end RKCert.Portable.SDIRK9FourthProductCover
end
'''
if '--emit'in sys.argv:dest.write_text(src)
else:assert dest.read_text()==src
print('nine portable root, unit-list and multiplicity-degree arithmetic statements')
