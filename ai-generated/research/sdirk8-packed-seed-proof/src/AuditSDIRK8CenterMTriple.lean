module

public import RKCert.ReviewedNative.SDIRK8CenterMProduct

@[expose] public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterMProduct

open CenterAProduct (Checked)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem threeChecked :
    Checked 4608 twoDifferences.2 (difference 7) threeDifferences := by
  unfold Checked IntegerPolyRootReplay.PackedResidueProduct.packedEq
  decide +kernel

end RKResearch.Certified.SDIRK8ACWordWitness.CenterMProduct
