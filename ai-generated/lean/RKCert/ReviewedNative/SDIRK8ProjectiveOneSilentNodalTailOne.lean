module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOneSilentNodalForms

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
open Graded.VerticalSexticProjection.One IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit ReducedNumerator Polynomial

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem t1_receipt : GridCircuit.check t1Circuit=true := by decide

theorem t1_read {K : Type*} [Field K] [CharZero K] (g v : K) :
    Bivariate.value g v t1=AffineNodal.cleared (Silent.tail dataOne g v (2*g)) 1:=by
  have h:=GridCircuit.vanishes g v _ t1_receipt
  change atPoint g v (Silent.clearedCircuit (Silent.tailCircuit dataOne true) 1)-Bivariate.value g v t1=0 at h
  rw [Silent.tailCircuit_read] at h
  exact (sub_eq_zero.mp h).symm

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.SilentOne
