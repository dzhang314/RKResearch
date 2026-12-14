module

public import AuditSDIRK8CenteredMomentCore
public import RKCert.ReviewedNative.SDIRK8CenteredOtherMomentsData
public import RKCert.ReviewedNative.SDIRK8PrimitiveMArmData

import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

def sigmaValue : Value := ⟨OtherData.sigmaContent,OtherData.sigmaResidue⟩

def piExpr : Packing.Expr :=
  .times (.atom PrimitiveASquare.primitiveSquare) (.atom PrimitiveMArm.squareOut.residue)

def piValue : Value :=
  ⟨squareAContent * PrimitiveMArm.squareOut.content * OtherData.piObservation.localScale,
    OtherData.piObservation.residue⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sigma_checked :
    add (scale squareAContent PrimitiveASquare.primitiveSquare)
        (scale PrimitiveMArm.squareOut.content PrimitiveMArm.squareOut.residue) =
      scale sigmaValue.content sigmaValue.residue := by
  decide +kernel

set_option exponentiation.threshold 1344 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem pi_checked :
    PackedExprObservation.check 1344 P piExpr OtherData.piObservation.quotient
      OtherData.piObservation.residue OtherData.piObservation.localScale := by
  unfold PackedExprObservation.check
  decide +kernel

theorem eval_sigma_values {K : Type*} [CommRing K] (y : K) :
    sigmaValue.read y = eval (scale squareAContent PrimitiveASquare.primitiveSquare) y +
      PrimitiveMArm.squareOut.read y := by
  have hs := congrArg (fun p : ZP => eval p y) sigma_checked
  rw [eval_add] at hs
  exact hs.symm

theorem eval_pi_values {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    piValue.read y = eval (scale squareAContent PrimitiveASquare.primitiveSquare) y *
      PrimitiveMArm.squareOut.read y := by
  have hp := PackedExprObservation.eval_at_root root pi_checked
  change eval PrimitiveASquare.primitiveSquare y * eval PrimitiveMArm.squareOut.residue y =
    (OtherData.piObservation.localScale : K) * eval OtherData.piObservation.residue y at hp
  calc
    _ = (squareAContent : K) * (PrimitiveMArm.squareOut.content : K) *
        ((OtherData.piObservation.localScale : K) * eval OtherData.piObservation.residue y) := by
      simp only [piValue, Value.read, eval_scale, Int.cast_mul, mul_assoc]
    _ = _ := by
      rw [← hp]
      simp only [Value.read, eval_scale]
      ring

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
