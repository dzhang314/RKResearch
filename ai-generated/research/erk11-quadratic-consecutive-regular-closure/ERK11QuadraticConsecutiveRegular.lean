module

/-! Cleared algebraic cores of the regular consecutive-clean closure. -/@[expose] public section
namespace RKResearch.ERK11QuadraticConsecutiveRegular
open Lean.Grind

theorem coordinateNullLine {R : Type} [CommRing R]
    (a b x y gr gs fr fs : R) :
    a*(gr*fs-gs*fr)-b*(-x*fs+y*fr) =
      fs*(a*gr+b*x)-fr*(a*gs+b*y) := by grind

theorem positiveProjectionFactor {R : Type} [CommRing R] (r : R) :
    3*(3*r^2-8*r+6)=(3*r-4)^2+2 := by grind

theorem centeredUniqueness (x y h m k : Int)
    (hx : -h ≤ x ∧ x ≤ h) (hy : -h ≤ y ∧ y ≤ h)
    (hm : 2*h < m) (hk : x-y=m*k) : x=y := by
  by_cases hzero : k = 0
  · rw [hzero, Int.mul_zero] at hk
    omega
  · have hpos : 0 < m := by omega
    by_cases hsign : 1 ≤ k
    · have hmul : m*1 ≤ m*k := Int.mul_le_mul_of_nonneg_left hsign (Int.le_of_lt hpos)
      omega
    · have hneg : k ≤ -1 := by omega
      have hmul : m*k ≤ m*(-1) := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hpos)
      omega

end RKResearch.ERK11QuadraticConsecutiveRegular
#print axioms RKResearch.ERK11QuadraticConsecutiveRegular.coordinateNullLine
#print axioms RKResearch.ERK11QuadraticConsecutiveRegular.positiveProjectionFactor
#print axioms RKResearch.ERK11QuadraticConsecutiveRegular.centeredUniqueness
