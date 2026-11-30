module

/-! Cleared scalar gates for the asymmetric vanishing-forward branch. -/@[expose] public section
namespace RKResearch.ERK11VanishingForward
open Lean.Grind

theorem conicParameterProduct {R : Type} [CommRing R] (r y k : R)
    (h : 15*y^2+(24*r-40)*y+9*r^2-36*r+30=0)
    (hk : k=15*(r+y)-10) :
    k*(6*r+20-k)=150 := by
  rw [hk]
  have e : (15*(r+y)-10)*(6*r+20-(15*(r+y)-10))-150 =
      -15*(15*y^2+(24*r-40)*y+9*r^2-36*r+30) := by grind
  rw [h] at e
  grind

theorem adjugateKernel {R : Type} [CommRing R] (a b c x y : R)
    (h0 : a*x+b*y=0) (h1 : b*x+c*y=0) :
    (a*c-b^2)*x=0 ∧ (a*c-b^2)*y=0 := by
  constructor
  · calc
      _ = c*(a*x+b*y)-b*(b*x+c*y) := by grind
      _ = 0 := by rw [h0,h1]; grind
  · calc
      _ = a*(b*x+c*y)-b*(a*x+b*y) := by grind
      _ = 0 := by rw [h0,h1]; grind

theorem chronologicalNorm {R : Type} [CommRing R] (a b s t x : R)
    (h : x^2-s*x+t=0) (e : a+b*x=0) :
    a^2+s*a*b+t*b^2=0 := by
  have ha : a= -b*x := by grind
  rw [ha]
  calc
    _ = b^2*(x^2-s*x+t) := by grind
    _ = 0 := by rw [h]; grind

end RKResearch.ERK11VanishingForward
#print axioms RKResearch.ERK11VanishingForward.conicParameterProduct
#print axioms RKResearch.ERK11VanishingForward.adjugateKernel
#print axioms RKResearch.ERK11VanishingForward.chronologicalNorm
