module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1356 : equalCheck radix (Circuit.encoded s1356) e1356=true := by decide

theorem factored1356 {R : Type*} [CommRing R] (g : R) :
    projection g 1 3 5 6=read g e1356 := by
  rw [← Circuit.encoded_spec,material1356]
  exact eq_of_packed g packed1356

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
