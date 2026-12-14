module

public import MArmGateSquare
public import MArmGatePair
public import MArmGatePrefix
public import MArmGateSuffix

public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm
open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

/-- All four independently checked arithmetic steps meet the centered-arm readout. -/
theorem eval_arm_checked {K : Type*} [CommRing K] {x : K} (root : eval P x = 0) :
    armOut.read x =
      eval CenterMProduct.centerM x *
        ((((eval (CenterAProduct.fixedCenter 1) x)^2 - (eval CenterMProduct.centerM x)^2) *
          ((eval (CenterAProduct.fixedCenter 4) x)^2 - (eval CenterMProduct.centerM x)^2)) *
          ((eval (CenterAProduct.fixedCenter 7) x)^2 - (eval CenterMProduct.centerM x)^2)) :=
  eval_arm root square_checked pair_checked prefix_checked suffix_checked

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm
