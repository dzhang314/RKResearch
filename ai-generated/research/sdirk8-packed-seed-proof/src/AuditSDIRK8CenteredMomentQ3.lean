module

public import AuditSDIRK8CenteredMomentCore
public import RKCert.ReviewedNative.SDIRK8CenteredOtherMomentsData
public import RKCert.ReviewedNative.SDIRK8PrimitiveMArmData

@[expose] public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay

def q3Expr : Packing.Expr :=
  momentExpr movingA movingB PrimitiveMArm.squareOut.residue OtherData.movingTap none

set_option exponentiation.threshold 960 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem q3_checked :
    PackedExprObservation.check 960 P q3Expr OtherData.q3.quotient
      OtherData.q3.residue OtherData.q3.localScale := by
  unfold PackedExprObservation.check
  decide +kernel

theorem q3_tap_scale_checked :
    dInt^2 * OtherData.movingTap = lambdaInt * PrimitiveMArm.squareOut.content := by
  decide +kernel

/-- Moving label 3 omits the a square; only the actual stored m-square
residue is used. Its previously paid square theorem gives its value. -/
theorem eval_q3_normalized {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    (lambdaInt : K)*eval movingA y -
      (OtherData.movingTap : K)*(eval PrimitiveMArm.squareOut.residue y*eval movingB y) +
      (spotInt : K)*eval IntegerGuard.ld y =
      (OtherData.q3.localScale : K)*eval OtherData.q3.residue y := by
  have h := eval_moment (A := movingA) (B := movingB)
    (u := PrimitiveMArm.squareOut.residue) (tap := OtherData.movingTap) (extra := none) root q3_checked
  simpa only [readExtra, add_zero] using h

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
