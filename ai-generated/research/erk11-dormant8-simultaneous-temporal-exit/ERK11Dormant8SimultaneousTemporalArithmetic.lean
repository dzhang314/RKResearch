module

/-! The normalized ordinary pencil uses one exact derivative-factor cancellation. -/@[expose] public section
namespace RKResearch.ERK11Dormant8SimultaneousTemporalArithmetic
open Lean.Grind

theorem derivativeFactor {R : Type} [CommRing R]
    (p xL xR u v p1 u1 c : R) :
    xL*(p*v)+(p*u)*xR-p1*(p*c)-p*u1 =
      p*(xL*v+xR*u-c*p1-u1) := by
  grind

theorem ordinaryEliminant {R : Type} [CommRing R] (t : R) :
    17*(19*t^2+6*t+2)-19*(17*t^2+5*t+17)=7*t-289 := by
  grind

theorem disjointQuadraticsAtLinearRoot :
    ((7*4-289 : Int) % 29) = 0 ∧
      ((19*4^2+6*4+2 : Int) % 29) = 11 := by decide

end RKResearch.ERK11Dormant8SimultaneousTemporalArithmetic
#print axioms RKResearch.ERK11Dormant8SimultaneousTemporalArithmetic.derivativeFactor
#print axioms RKResearch.ERK11Dormant8SimultaneousTemporalArithmetic.ordinaryEliminant
#print axioms RKResearch.ERK11Dormant8SimultaneousTemporalArithmetic.disjointQuadraticsAtLinearRoot
