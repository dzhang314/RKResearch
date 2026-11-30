module

/-! Scalar numerator of the true two-stage response moment inverse. -/@[expose] public section
namespace RKResearch.ERK11NeighborPrimitiveSquareArithmetic
open Lean.Grind

theorem twoStateQuadratic {R : Type} [CommRing R]
    (b₀ b₁ f₀ f₁ u₀ u₁ : R) :
    ((b₀+b₁)*(b₀*f₀^2+b₁*f₁^2)-(b₀*f₀+b₁*f₁)^2) *
        (b₀*u₀^2+b₁*u₁^2) =
      (b₀*f₀^2+b₁*f₁^2)*(b₀*u₀+b₁*u₁)^2
      -2*(b₀*f₀+b₁*f₁)*(b₀*u₀+b₁*u₁)*(b₀*u₀*f₀+b₁*u₁*f₁)
      +(b₀+b₁)*(b₀*u₀*f₀+b₁*u₁*f₁)^2 := by
  grind

theorem twoStateDeterminant {R : Type} [CommRing R]
    (b₀ b₁ f₀ f₁ : R) :
    (b₀+b₁)*(b₀*f₀^2+b₁*f₁^2)-(b₀*f₀+b₁*f₁)^2 =
      b₀*b₁*(f₁-f₀)^2 := by
  grind

theorem firstWitnessDiff : ((1-8 : Int) % 29) = 22 := by decide
theorem secondWitnessDiff : ((19-20 : Int) % 37) = 36 := by decide

end RKResearch.ERK11NeighborPrimitiveSquareArithmetic
#print axioms RKResearch.ERK11NeighborPrimitiveSquareArithmetic.twoStateQuadratic
#print axioms RKResearch.ERK11NeighborPrimitiveSquareArithmetic.twoStateDeterminant
#print axioms RKResearch.ERK11NeighborPrimitiveSquareArithmetic.firstWitnessDiff
#print axioms RKResearch.ERK11NeighborPrimitiveSquareArithmetic.secondWitnessDiff
