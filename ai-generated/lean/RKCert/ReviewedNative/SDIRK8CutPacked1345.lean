module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1345 : equalCheck radix (Circuit.encoded s1345) e1345=true := by decide

theorem factored1345 {R : Type*} [CommRing R] (g : R) :
    projection g 1 3 4 5=read g e1345 := by
  rw [← Circuit.encoded_spec,material1345]
  exact eq_of_packed g packed1345

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
