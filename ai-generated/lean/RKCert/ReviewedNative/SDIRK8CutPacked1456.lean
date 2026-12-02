module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1456 : equalCheck radix (Circuit.encoded s1456) e1456=true := by decide

theorem factored1456 {R : Type*} [CommRing R] (g : R) :
    projection g 1 4 5 6=read g e1456 := by
  rw [← Circuit.encoded_spec,material1456]
  exact eq_of_packed g packed1456

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
