module

public import AuditSDIRK8PrimitiveFMultiplication
public import AuditSDIRK8CenteredMomentCore
public import RKCert.ReviewedNative.SDIRK8PrimitiveCData
public import RKCert.ReviewedNative.SDIRK8PrimitiveTerminalData
public import RKCert.ReviewedNative.SDIRK8PrimitiveEAttachmentData

import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF

open CenteredF (dInt lambdaInt)

/-- Avoid duplicating the existing large data as new integer literals. -/
def reducedCCommon : Int := PrimitiveC.groupedCommon / dInt^20
def reducedTau0 : Int := PrimitiveCTerminal.Data.tau0 / dInt
def uDenInt : Int := Int.ofNat PrimitiveEAttachment.Data.uDen

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scale_splits_checked :
    dInt^20*reducedCCommon = PrimitiveC.groupedCommon ∧
    dInt*reducedTau0 = PrimitiveCTerminal.Data.tau0 ∧
    13*dInt = Int.ofNat IntegerGuard.D := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Exact 40,248-bit integer arithmetic, with all 61 common d factors
removed from the observation. k here is the E attachment's scalar,
not Data.finalLocal, which is already in finalContent. -/
theorem reduced_scale_checked :
    reducedCCommon*PrimitiveC.groupedLocal*finalContent*PrimitiveEAttachment.Data.k*reducedTau0 =
      (4^20*161280^5*180*13^94)*dInt^33*lambdaInt^5*uDenInt := by
  decide +kernel

private theorem restore_scales (d C c h F k T t D l U : Int)
    (hc : d^20*c = C) (ht : d*t = T) (hd : 13*d = D)
    (hpay : c*h*F*k*t = (4^20*161280^5*180*13^94)*d^33*l^5*U) :
    C*h*(d^40*F)*k*T = (4^20*161280^5*180)*D^94*l^5*U := by
  calc
    _ = d^61*(c*h*F*k*t) := by rw [← hc, ← ht]; ring
    _ = _ := by rw [hpay, ← hd]; ring

/-- The exact scale matching the old proof factors, before specializing
an integer at any selector root. No quotient of a stage factor occurs. -/
theorem total_scale_checked :
    PrimitiveC.groupedCommon*PrimitiveC.groupedLocal*(dInt^40*finalContent)*
        PrimitiveEAttachment.Data.k*PrimitiveCTerminal.Data.tau0 =
      (4^20*161280^5*180)*(Int.ofNat IntegerGuard.D)^94*lambdaInt^5*uDenInt :=
  restore_scales dInt PrimitiveC.groupedCommon reducedCCommon PrimitiveC.groupedLocal
    finalContent PrimitiveEAttachment.Data.k PrimitiveCTerminal.Data.tau0
    reducedTau0 (Int.ofNat IntegerGuard.D) lambdaInt uDenInt scale_splits_checked.1
    scale_splits_checked.2.1 scale_splits_checked.2.2 reduced_scale_checked

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF
