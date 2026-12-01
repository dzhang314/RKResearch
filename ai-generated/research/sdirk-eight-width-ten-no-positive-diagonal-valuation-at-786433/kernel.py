from pathlib import Path
import sys
n='SDIRK8WidthTenNoPositiveValuation';D=Path(__file__).resolve().parent;p=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
s="""module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenNoPositiveValuation

def addCoeffs : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: addCoeffs xs ys

def mulCoeffs : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => addCoeffs (bs.map (fun b => a*b)) (0 :: mulCoeffs as bs)

theorem sharedLeadingBezout :
    addCoeffs (mulCoeffs [-69,65,-20,2] [-27501,41475,-21554,4654,-357])
      (mulCoeffs [-608,1148,-825,284,-47,3] [3121,-1754,238]) =
        [1,0,0,0,0,0,0,0] := by decide

theorem halfFaceProduct :
    mulCoeffs [-5040,60,1] (mulCoeffs (mulCoeffs [-56,1] [-56,1])
      (mulCoeffs [126,1] [126,1])) =
        [-250927165440,7965941760,36945216,-2246160,-5852,200,1] := by decide

theorem halfFaceUnitResidues :
    ([-250927165440,7965941760,36945216,-2246160,-5852,200,1] : List Int).map
      (fun z => z % 786433) = [11870,161903,769298,113139,780581,200,1] := by decide

theorem jointCentreCounts :
    1+2+4+6+6 = 19 ∧ 5+3*2+2*3+6 = 23 := by decide

end RKCert.Portable.SDIRK8WidthTenNoPositiveValuation
"""
names=('sharedLeadingBezout','halfFaceProduct','halfFaceUnitResidues','jointCentreCounts')
for t in names:s+='#print axioms RKCert.Portable.'+n+'.'+t+'\n'
if '--emit'in sys.argv:p.write_text(s)
else:assert p.read_text()==s
print('kernel source: original weighted-leading integer Bezout, half-face product and all seven residues, two exact joint-centre counts')
