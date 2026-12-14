module

public import RKCert.ReviewedNative.SDIRK8CenterMProduct

@[expose] public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterMProduct

open CenterAProduct (Checked)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem twoChecked :
    Checked 3072 (difference 1) (difference 4) twoDifferences := by
  unfold Checked IntegerPolyRootReplay.PackedResidueProduct.packedEq
  decide +kernel

end RKResearch.Certified.SDIRK8ACWordWitness.CenterMProduct
