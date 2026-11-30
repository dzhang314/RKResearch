module

/-! Portable scalar cores; the field transfers and actual tableau hypotheses are separate. -/@[expose] public section
namespace RKResearch.ERK11Dormant8GenuineQuartic
open Lean.Grind
theorem quarticClockMoment {R : Type} [CommRing R]
    (γ q₀ q₁ q₂ q₃ q₄ m₅ m₆ m₇ m₈ m₉ out : R)
    (h₅ : m₅=0) (h₆ : m₆=0) (h₇ : m₇=0) (h₈ : m₈=0) (h₉ : m₉=1)
    (h : out=γ*(q₀*m₅+q₁*m₆+q₂*m₇+q₃*m₈+q₄*m₉)) : out=γ*q₄ := by
  rw [h,h₅,h₆,h₇,h₈,h₉]
  grind

theorem topCoefficientTransfer {R : Type} [CommRing R]
    (p₁ b₇ q₄ lam : R) (h : p₁*b₇-q₄^2=lam) : p₁*b₇=q₄^2+lam := by grind

theorem widthInventory :
  192+1751+36*2+18*2+4*3+12*3+12*3+15*3+11*4+11*4+57*12+
    12*14+8*208=(4784:Nat) ∧ 29*84+25*98=(4886:Nat) := by decide

theorem plateauResidues :
  ((30*22-38:Int)%41)=7 ∧ ((30*27-11:Int)%41)=20 ∧
  ((22*11-27*38:Int)%41)=36 := by decide
end RKResearch.ERK11Dormant8GenuineQuartic
#print axioms RKResearch.ERK11Dormant8GenuineQuartic.quarticClockMoment
#print axioms RKResearch.ERK11Dormant8GenuineQuartic.topCoefficientTransfer
#print axioms RKResearch.ERK11Dormant8GenuineQuartic.widthInventory
#print axioms RKResearch.ERK11Dormant8GenuineQuartic.plateauResidues
