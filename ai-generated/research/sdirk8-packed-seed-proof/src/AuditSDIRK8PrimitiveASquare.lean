module

public import RKCert.ReviewedNative.PackedResidueScaleReadout
public import RKCert.ReviewedNative.SDIRK8CenterAProduct
public import RKCert.ReviewedNative.SDIRK8PrimitiveASquareScales

@[expose] public section

/-! One primitive centered square at the existing selector. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveASquare

open IntegerPolyRootReplay IntegerPolyRootReplay.PackedResidueProduct

def primitiveInput : ZP :=
  CenterAProduct.centerA.map (fun a => a / inputContent)

def answer : ZP × ZP := candidates 1152 28 P primitiveInput primitiveInput

def primitiveSquare : ZP :=
  answer.2.map (fun a => a / localContent)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem input_reassembled : scale inputContent primitiveInput = CenterAProduct.centerA := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem checked :
    packedEq 1152 P primitiveInput primitiveInput answer.1 (scale localContent primitiveSquare) ∧
    coefficientCost P primitiveInput primitiveInput answer.1 (scale localContent primitiveSquare) <
      2^1152 := by
  unfold packedEq
  decide +kernel

set_option exponentiation.threshold 1152 in
theorem eval_square {K : Type*} [CommRing K] {x : K} (root : eval P x = 0) :
    eval (scale (inputContent*inputContent*localContent) primitiveSquare) x =
      (eval CenterAProduct.centerA x)^2 := by
  simpa only [input_reassembled, pow_two] using
    eval_scaled_product (w := 1152) (P := P) (p := primitiveInput)
      (q := primitiveInput) (quotient := answer.1) (r := primitiveSquare)
      root inputContent inputContent localContent checked.1 checked.2

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveASquare
