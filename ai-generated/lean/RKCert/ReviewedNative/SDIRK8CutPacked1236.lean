module

public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.SDIRK8CutTensorMaterialA
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.PackedCuts
open RKResearch.Certified.IntegerPolyRootReplay RKResearch.Certified.IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem packed1236 : equalCheck radix (Circuit.encoded s1236) e1236=true := by decide

theorem factored1236 {R : Type*} [CommRing R] (g : R) :
    projection g 1 2 3 6=read g e1236 := by
  rw [← Circuit.encoded_spec,material1236]
  exact eq_of_packed g packed1236

end RKResearch.Certified.Graded.IntegralWord.PackedCuts
