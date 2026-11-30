module

/-! Scalar consequence of an internal carrier pair before both donor rows. -/@[expose] public section
namespace RKResearch.ERK11LowCarrierThirdClean
open Lean.Grind

theorem commonAffineZero {R : Type} [CommRing R] (a b c d x : R)
    (h1 : a+b*x=0) (h2 : c+d*x=0) : a*d-b*c=0 := by
  have ha : a= -b*x := by grind
  have hc : c= -d*x := by grind
  rw [ha,hc]
  grind

theorem dependentModuloThird {R : Type} [CommRing R]
    (a b c d g h x y z : R) :
    let p := a*x+b*y+g*z
    let q := c*x+d*y+h*z
    p*d-q*b=(a*d-b*c)*x+(g*d-h*b)*z := by
  dsimp
  grind

theorem orderCensus : 28*24=48+120+504 := by decide

end RKResearch.ERK11LowCarrierThirdClean
#print axioms RKResearch.ERK11LowCarrierThirdClean.commonAffineZero
#print axioms RKResearch.ERK11LowCarrierThirdClean.dependentModuloThird
#print axioms RKResearch.ERK11LowCarrierThirdClean.orderCensus
