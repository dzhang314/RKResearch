module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialB
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1346 : equalCheck radix (Circuit.encoded s1346) e1346=true := by decide

theorem factored1346 {R : Type*} [CommRing R] (g : R) :
    projection g 1 3 4 6=read g e1346 := by
  rw [← Circuit.encoded_spec,material1346]
  exact eq_of_packed g packed1346

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
