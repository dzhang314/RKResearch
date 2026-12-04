module

public import RKCert.ReviewedNative.SDIRK8FourthTapCofactors
public import RKCert.ReviewedNative.SDIRK8SingleVerticalAffineClock
public import RKCert.ReviewedNative.SDIRK8SingleVerticalAffineMass
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Eliminate the regular fourth abscissa from the fourth-tap divisor
and the strict pencil. Both expressions are affine in that abscissa. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit DelayedRatio.FourthTaps
variable {K : Type*} [Field K]

def fourthGateAtZero : Outer :=
  [.atom [0,-12],.atom [0,-14],.atom [0,54],.atom [0,28],.atom [0,-42],.atom [0,10]]
def fourthGateSlope : Outer :=
  [.atom [4],.atom [6],.atom [-16],.atom [-16],.atom [12],.atom [-2]]

theorem fourthGate_polynomial (g v a : K) :
    clockGate g v a=Bivariate.value g v fourthGateAtZero+a*Bivariate.value g v fourthGateSlope:=by
  simp [clockGate,fourthGateAtZero,fourthGateSlope,DelayedRatio.beta,DelayedRatio.slope,
    DelayedRatio.feed,Bivariate.value,Packing.read,IntegerPolyRootReplay.eval]
  ring

def fourthGateCircuit (d : CellData) : Circuit :=
  .minus (.times (.minus (detCircuit d true .hop) (detCircuit d false .hop)) (.atom fourthGateAtZero))
    (.times (detCircuit d false .hop) (.atom fourthGateSlope))

def fourthGateCross (d : CellData) (g v : K) : K :=
  (modelDet d .hop g v 1-modelDet d .hop g v 0)*Bivariate.value g v fourthGateAtZero-
    modelDet d .hop g v 0*Bivariate.value g v fourthGateSlope

theorem fourthGateCircuit_read (d : CellData) (g v : K) :
    atPoint g v (fourthGateCircuit d)=fourthGateCross d g v:=by
  simp only [fourthGateCircuit,fourthGateCross,atPoint,detCircuit_read]
  rfl

theorem gate_at_fourth (d : CellData) {g v a : K} (fourth : FourthAbscissa d g v a)
    (cross : fourthGateCross d g v≠0) : clockGate g v a≠0:=by
  change modelDet d .hop g v 1-modelDet d .hop g v 0≠0 ∧
    a= -modelDet d .hop g v 0/(modelDet d .hop g v 1-modelDet d .hop g v 0) at fourth
  have eq:=(eq_div_iff fourth.1).mp fourth.2
  intro lost
  rw [fourthGate_polynomial] at lost
  apply cross
  unfold fourthGateCross
  linear_combination (modelDet d .hop g v 1-modelDet d .hop g v 0)*lost-
    Bivariate.value g v fourthGateSlope*eq

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
