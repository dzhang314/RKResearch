module

/-! Cleared scalar parts of the dormant-8 weight-port argument. -/@[expose] public section
namespace RKResearch.ERK11Dormant8WeightPortArithmetic
open Lean.Grind

theorem momentDetProducts {R : Type} [CommRing R]
    (p q r x y : R) (h₀ : p*x+q*y = 0) (h₁ : q*x+r*y = 0) :
    (p*r-q^2)*x = 0 ∧ (p*r-q^2)*y = 0 := by
  constructor
  · calc
      _ = r*(p*x+q*y)-q*(q*x+r*y) := by grind
      _ = _ := by rw [h₀,h₁]; grind
  · calc
      _ = p*(q*x+r*y)-q*(p*x+q*y) := by grind
      _ = _ := by rw [h₀,h₁]; grind

theorem momentDetUnit {R : Type} [CommRing R]
    (p q r x y u : R) (hi : u*(p*r-q^2)=1)
    (h₀ : p*x+q*y = 0) (h₁ : q*x+r*y = 0) : x=0 ∧ y=0 := by
  have h := momentDetProducts p q r x y h₀ h₁
  constructor
  · calc
      _ = (u*(p*r-q^2))*x := by rw [hi] <;> grind
      _ = u*((p*r-q^2)*x) := by grind
      _ = _ := by rw [h.1] <;> grind
  · calc
      _ = (u*(p*r-q^2))*y := by rw [hi] <;> grind
      _ = u*((p*r-q^2)*y) := by grind
      _ = _ := by rw [h.2] <;> grind

theorem dormantRead {R : Type} [CommRing R]
    (A B u η : R) (hu : u*A=1) (h : B+η*A=0) : η=-u*B := by
  calc
    η = η*(u*A) := by rw [hu] <;> grind
    _ = u*(B+η*A)-u*B := by grind
    _ = _ := by rw [h]; grind

end RKResearch.ERK11Dormant8WeightPortArithmetic
#print axioms RKResearch.ERK11Dormant8WeightPortArithmetic.momentDetProducts
#print axioms RKResearch.ERK11Dormant8WeightPortArithmetic.momentDetUnit
#print axioms RKResearch.ERK11Dormant8WeightPortArithmetic.dormantRead
