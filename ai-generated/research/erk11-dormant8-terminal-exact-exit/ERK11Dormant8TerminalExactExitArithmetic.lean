module

/-! Scalar algebra for a pure endpoint plateau, projective geometry and paid weight. -/@[expose] public section
namespace RKResearch.ERK11Dormant8TerminalExactExitArithmetic
open Lean.Grind

theorem samePlateauCoefficientZero {R : Type} [CommRing R]
    (x p g f₁ f₂ h inv : R)
    (e₁ : x=g*p+h*f₁) (e₂ : x=g*p+h*f₂)
    (hinv : inv*(f₁-f₂)=1) : h=0 := by
  have hz : h*(f₁-f₂)=0 := by grind
  calc
    h = (inv*(f₁-f₂))*h := by rw [hinv]; grind
    _ = inv*(h*(f₁-f₂)) := by grind
    _ = 0 := by rw [hz]; grind

theorem projectiveDeterminant {R : Type} [CommRing R]
    (lam l₀ l₁ r₀ r₁ : R)
    (hl : lam*l₀=l₁) (hr : lam*r₀=r₁) :
    l₀*r₁-l₁*r₀=0 := by grind

theorem trueMassClearing {R : Type} [CommRing R]
    (n d lam l₀ l₁ : R)
    (h₁ : (d-36*n)*lam=6*n) (h₂ : lam*l₀=l₁) :
    6*n*l₀-(d-36*n)*l₁=0 := by
  calc
    6*n*l₀-(d-36*n)*l₁ =
        ((d-36*n)*lam)*l₀-(d-36*n)*l₁ := by rw [h₁]
    _ = _ := by grind

theorem projectionDegreeLedger :
    138+8*2+8*132+12+12*2+12*2+15+20*2+40+57*2+60+132+215+515=(2401:Nat) := by decide

end RKResearch.ERK11Dormant8TerminalExactExitArithmetic
#print axioms RKResearch.ERK11Dormant8TerminalExactExitArithmetic.samePlateauCoefficientZero
#print axioms RKResearch.ERK11Dormant8TerminalExactExitArithmetic.projectiveDeterminant
#print axioms RKResearch.ERK11Dormant8TerminalExactExitArithmetic.trueMassClearing
#print axioms RKResearch.ERK11Dormant8TerminalExactExitArithmetic.projectionDegreeLedger
