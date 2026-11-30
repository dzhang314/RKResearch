
module

public import DonorResidualCode
public import SquarePolynomialCode

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh FinalQuadratic
set_option maxRecDepth 140000
set_option maxHeartbeats 0

def sigmaNods : List Nat := [1304,8,0,1,2,9]
def sigmaPhy (j : Nat) : Nat := if j=0 then 0 else j+5
def source2Ref : Ref := arRef.mul (arRef.lit 2 1) (some scaleAddr)
def sigmaAmpRef : Ref :=
  divR arRef
    (subR arRef (arRef.mul (arRef.lit 3 1) (ev arRef source2Ref (gIds.map some))) (arRef.lit 1 1))
    (some 6)
def sigmaBaryRef (i : Nat) : List Ref := poly arRef (leaveOut (sigmaNods.map some) i)
def sigmaScalarRef (i : Nat) : Ref :=
  let coeff := sigmaBaryRef i
  arRef.mul (arRef.neg (arRef.inv (ev arRef (some sigmaNods[i]!) coeff)))
    (arRef.add (arRef.mul (arRef.lit 3 1) (ev arRef source2Ref coeff))
      (arRef.mul sigmaAmpRef (ev arRef (some 3) coeff)))

theorem sigmaAmpReg : sigmaAmpRef=some sigmaIds[12]! := by decide +kernel
theorem sigmaMoment_0 : sigmaScalarRef 0=some sigmaIds[sigmaPhy 0]! := by decide +kernel
theorem sigmaMoment_1 : sigmaScalarRef 1=some sigmaIds[sigmaPhy 1]! := by decide +kernel
theorem sigmaMoment_2 : sigmaScalarRef 2=some sigmaIds[sigmaPhy 2]! := by decide +kernel
theorem sigmaMoment_3 : sigmaScalarRef 3=some sigmaIds[sigmaPhy 3]! := by decide +kernel
theorem sigmaMoment_4 : sigmaScalarRef 4=some sigmaIds[sigmaPhy 4]! := by decide +kernel
theorem sigmaMoment_5 : sigmaScalarRef 5=some sigmaIds[sigmaPhy 5]! := by decide +kernel

theorem sigmaMoment (i : Nat) (hi:i<6) :
    sigmaScalarRef i=some sigmaIds[sigmaPhy i]! := by
  have g : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sigmaMoment_0
  · exact sigmaMoment_1
  · exact sigmaMoment_2
  · exact sigmaMoment_3
  · exact sigmaMoment_4
  · exact sigmaMoment_5
theorem sigmaRoughCode :
    (sigmaIds[3]! = 13) ∧ (sigmaIds[4]! = 10) ∧
    (sigmaIds[1]! = zeroAddr) ∧ (sigmaIds[2]! = zeroAddr) ∧ (sigmaIds[5]! =zeroAddr) ∧
    (sigmaIds[11]! =zeroAddr) ∧ (sigmaIds[13]! =zeroAddr) := by decide +kernel

#print axioms sigmaAmpReg
#print axioms sigmaMoment_0
#print axioms sigmaRoughCode
end ERKPhysical.Donor

