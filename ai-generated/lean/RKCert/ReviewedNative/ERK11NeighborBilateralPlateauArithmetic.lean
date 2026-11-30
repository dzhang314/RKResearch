module

/-! Scalar checks for the endpoint-normalized bilateral ordinary plateau laws. -/@[expose] public section
namespace RKResearch.ERK11NeighborBilateralPlateauArithmetic
open Lean.Grind

theorem affineTimesCubic {R : Type} [CommRing R]
    (a₀ a₁ h₀ h₁ h₂ h₃ x : R) :
    (a₀ + a₁*x)*(h₀ + h₁*x + h₂*x^2 + h₃*x^3) =
      a₀*h₀ + (a₀*h₁ + a₁*h₀)*x + (a₀*h₂ + a₁*h₁)*x^2 +
        (a₀*h₃ + a₁*h₂)*x^3 + a₁*h₃*x^4 := by
  grind

theorem twoHullThirdPool {R : Type} [CommRing R]
    (q p own other aL aR hL hR u μ d : R)
    (h₁ : q - p*own = aL*hL)
    (h₂ : q - p*other = aR*hR)
    (h₃ : aL*aR = p*u + μ*d) :
    p*(q*(own+other)-p*own*other+hL*hR*u) - q^2 =
        -μ*hL*hR*d := by
  calc
    _ = -(q - p*own)*(q - p*other) + p*hL*hR*u := by grind
    _ = -(aL*hL)*(aR*hR) + p*hL*hR*u := by rw [h₁,h₂]
    _ = -μ*hL*hR*d := by
      have h : -(aL*hL)*(aR*hR) = -(aL*aR)*hL*hR := by grind
      rw [h,h₃]
      grind

theorem bilateralAtPlateau {R : Type} [CommRing R]
    (q f fOpp own c opp u : R) (h : q = c*own) :
    q*(fOpp-f) + c*opp*u = c*(own*(fOpp-f)+opp*u) := by
  rw [h]
  grind

theorem witnessLeftSlope : ((5*6-19*0 : Int) % 29) = 1 := by decide
theorem witnessRightSlope : ((26*27-11*7 : Int) % 29) = 16 := by decide

end RKResearch.ERK11NeighborBilateralPlateauArithmetic
#print axioms RKResearch.ERK11NeighborBilateralPlateauArithmetic.affineTimesCubic
#print axioms RKResearch.ERK11NeighborBilateralPlateauArithmetic.twoHullThirdPool
#print axioms RKResearch.ERK11NeighborBilateralPlateauArithmetic.bilateralAtPlateau
#print axioms RKResearch.ERK11NeighborBilateralPlateauArithmetic.witnessLeftSlope
#print axioms RKResearch.ERK11NeighborBilateralPlateauArithmetic.witnessRightSlope
