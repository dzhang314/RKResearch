module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1234 : equalCheck radix (Circuit.encoded s1234) e1234=true := by decide

theorem factored1234 {R : Type*} [CommRing R] (g : R) :
    projection g 1 2 3 4=read g e1234 := by
  rw [← Circuit.encoded_spec,material1234]
  exact eq_of_packed g packed1234

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
