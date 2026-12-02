module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1256 : equalCheck radix (Circuit.encoded s1256) e1256=true := by decide

theorem factored1256 {R : Type*} [CommRing R] (g : R) :
    projection g 1 2 5 6=read g e1256 := by
  rw [← Circuit.encoded_spec,material1256]
  exact eq_of_packed g packed1256

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
