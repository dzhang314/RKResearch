module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed3456 : equalCheck radix (Circuit.encoded s3456) e3456=true := by decide

theorem factored3456 {R : Type*} [CommRing R] (g : R) :
    projection g 3 4 5 6=read g e3456 := by
  rw [← Circuit.encoded_spec,material3456]
  exact eq_of_packed g packed3456

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
