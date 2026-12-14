module

public import RKCert.ReviewedNative.PackedResidueProduct
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessIntegerGuard

@[expose] public section

/-! One real witness seed product, with no supplied product or quotient coefficients.
No complete inverse-product, tableau, real-root or order condition is checked here. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PackedSeedPilot

open IntegerPolyRootReplay
open IntegerPolyRootReplay.PackedResidueProduct

def width : Nat := 1536

def seedCandidate : ZP × ZP :=
  candidates width 28 P IntegerGuard.ad IntegerGuard.md

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem seedPacked :
    packedEq width P IntegerGuard.ad IntegerGuard.md seedCandidate.1 seedCandidate.2 := by
  unfold packedEq
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem seedSmall :
    coefficientCost P IntegerGuard.ad IntegerGuard.md seedCandidate.1 seedCandidate.2 <
      2^width := by
  decide +kernel

theorem seedProductAtRoot {K : Type*} [CommRing K] {x : K}
    (root : eval P x = 0) :
    eval seedCandidate.2 x = eval IntegerGuard.ad x * eval IntegerGuard.md x :=
  remainder_sound root seedPacked seedSmall

/-- A nonzero polynomial, base minus X, mimics the zero remainder at the
packing point. The size guard, independently, rejects this candidate. -/
def wrongZeroRemainder : ZP := [Int.ofNat (2^width),-1]

theorem wrongZeroRemainder_rejected :
    packedEq width P [] [] [] wrongZeroRemainder ∧
      ¬ coefficientCost P [] [] [] wrongZeroRemainder < 2^width := by
  unfold packedEq coefficientCost
  decide +kernel

end RKResearch.Certified.SDIRK8ACWordWitness.PackedSeedPilot
