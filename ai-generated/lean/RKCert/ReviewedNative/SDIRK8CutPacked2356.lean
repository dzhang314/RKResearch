module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed2356 : equalCheck radix (Circuit.encoded s2356) e2356=true := by decide

theorem factored2356 {R : Type*} [CommRing R] (g : R) :
    projection g 2 3 5 6=read g e2356 := by
  rw [← Circuit.encoded_spec,material2356]
  exact eq_of_packed g packed2356

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
