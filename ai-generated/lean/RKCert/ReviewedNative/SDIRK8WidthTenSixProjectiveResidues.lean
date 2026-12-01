module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues

theorem projectionCaps :
    ([270 * 68 + 918 * 39, 270 * 68 + 918 * 40,
      270 * 79 + 918 * 43, 270 * 79 + 918 * 44] : List Nat) =
    [54162, 55080, 60804, 61722] := by decide

theorem interpolationMargin : 61722 + 604 < 65536 := by decide

def splitDegrees : List (Nat × Nat) :=
  [(1,4), (2,2), (4,2), (6,2), (7,3), (12,36), (15,2), (20,2), (23,2)]

theorem supportDegree : (splitDegrees.map Prod.fst).sum = 90 := by decide

theorem affineGcdDegree :
    4186 + (splitDegrees.map (fun p => p.1 * p.2)).sum = 4783 := by decide

theorem soleLinearResidue : 6 * 655361 % 786433 = 1 := by decide

end RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues
#print axioms RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues.projectionCaps
#print axioms RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues.interpolationMargin
#print axioms RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues.supportDegree
#print axioms RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues.affineGcdDegree
#print axioms RKCert.Portable.SDIRK8WidthTenSixProjectiveResidues.soleLinearResidue
