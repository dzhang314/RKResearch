module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialC
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed2346 : equalCheck radix (Circuit.encoded s2346) e2346=true := by decide

theorem factored2346 {R : Type*} [CommRing R] (g : R) :
    projection g 2 3 4 6=read g e2346 := by
  rw [← Circuit.encoded_spec,material2346]
  exact eq_of_packed g packed2346

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
