module

public import AuditQuadraticFitA
public import RKCert.ReviewedNative.SDIRK8PrimitiveMArmData
public import RKCert.ReviewedNative.SDIRK8Q4CenteredMomentData

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (s4 k4 part)
open CubicCoeffGate (v d kt)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

def u4 := MovingCubic.out 4 s4 k4
def u5 := MovingCubic.out 5 s4 k4
def vm := d^3 * u4.content * u5.content / γ
theorem scaleM : γ * vm = d^3 * u4.content * u5.content := by decide +kernel

def qM : Value := ⟨CenteredF.Q4Data.localScale,CenteredF.Q4Data.residue⟩
def sqM := v PrimitiveMArm.squareOut
def pairM := v PrimitiveMArm.pairOut
def triM := v PrimitiveMArm.tripleOut

-- triM = pairM*(S2-sqM) at P-roots; each term therefore subtracts triM.
def weightedM :=
  c0 ⊠ (S0 ⊠ X0 sqM pairM ⊟ triM) ⊞
  c1 ⊠ (S1 ⊠ X1 sqM pairM ⊟ triM) ⊞
  c2 ⊠ (S2 ⊠ pairM ⊟ triM)

def Fm := 5 ⊙ v kt ⊠ v qM ⊠ weightedM ⊟ (16*vm) ⊙ G ⊠ .atom u4.residue ⊠ .atom u5.residue
def gm := kt.content * qM.content * PrimitiveMArm.tripleOut.content
def testM := gate Fm gm 87
def leftM :=
  part (-57) 4 ++ part (-53) 4 ++ part (-49) 4 ++ part (-45) 4 ++ part (-41) 4 ++
  part (-37) 4 ++ part (-33) 4 ++ part (-29) 4 ++ part (-25) 4 ++ part (-21) 4
def middleM :=
  part (-17) 4 ++ part (-13) 4 ++ part (-9) 4 ++ part (-5) 4 ++ part (-1) 4 ++
  part 3 4 ++ part 7 4 ++ part 11 4 ++ part 15 4 ++ part 19 4
def rightM :=
  part 23 4 ++ part 27 4 ++ part 31 4 ++ part 35 4 ++ part 39 4 ++
  part 43 4 ++ part 47 4 ++ part 51 4 ++ part 55 3
def gridM := leftM ++ middleM ++ rightM

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem distinctM : gridM.Nodup := by decide +kernel
theorem sizeM : budget testM ≤ gridM.length := by decide +kernel

private theorem m0 : check testM (part (-57) 4) = true := by decide +kernel
private theorem m1 : check testM (part (-53) 4) = true := by decide +kernel
private theorem m2 : check testM (part (-49) 4) = true := by decide +kernel
private theorem m3 : check testM (part (-45) 4) = true := by decide +kernel
private theorem m4 : check testM (part (-41) 4) = true := by decide +kernel
private theorem m5 : check testM (part (-37) 4) = true := by decide +kernel
private theorem m6 : check testM (part (-33) 4) = true := by decide +kernel
private theorem m7 : check testM (part (-29) 4) = true := by decide +kernel
private theorem m8 : check testM (part (-25) 4) = true := by decide +kernel
private theorem m9 : check testM (part (-21) 4) = true := by decide +kernel

theorem paidMLeft : check testM leftM = true := by
  simp only [leftM, check_append, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  rfl

end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
