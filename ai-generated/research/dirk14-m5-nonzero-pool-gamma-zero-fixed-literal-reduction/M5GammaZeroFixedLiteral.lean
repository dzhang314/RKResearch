module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroFixedLiteral

open Lean.Grind

theorem cubicHullForcesTarget {K : Type} [CommRing K]
    (p r s V v₂ v₃ U : K)
    (rhs₂ : v₂=p*V) (rhs₃ : v₃=p*v₂)
    (hull : v₃-(r+s)*v₂+r*s*V=0) (guard : V*U=1) :
    (p-r)*(p-s)=0 := by
  have h : V*((p-r)*(p-s))=0 := by
    calc
      _ = p*(p*V)-(r+s)*(p*V)+r*s*V := by grind only
      _ = 0 := by rw [←rhs₂,←rhs₃]; exact hull
  calc
    (p-r)*(p-s) = (V*U)*((p-r)*(p-s)) := by rw [guard]; grind only
    _ = (V*((p-r)*(p-s)))*U := by grind only
    _ = 0 := by rw [h]; grind only

theorem twoValueMassSquare {K : Type} [CommRing K]
    (a b w₁ w₂ : K) (first : a*w₁+b*w₂=0)
    (second : a*a*w₁+b*b*w₂=0) :
    a*b*(w₁+w₂)=0 := by
  calc
    _ = (a+b)*(a*w₁+b*w₂)-(a*a*w₁+b*b*w₂) := by grind only
    _ = 0 := by rw [first,second]; grind only

theorem fourthMomentFromSquare {K : Type} [CommRing K]
    (m₂ m₃ m₄ p k z : K)
    (s : m₄-2*p*m₃+p*p*m₂=k*k*z)
    (h₂ : m₂=0) (h₃ : m₃=0) (hZ : z=0) : m₄=0 := by
  grind only

end RKResearch.DIRK14.M5GammaZeroFixedLiteral

#print axioms RKResearch.DIRK14.M5GammaZeroFixedLiteral.cubicHullForcesTarget
#print axioms RKResearch.DIRK14.M5GammaZeroFixedLiteral.twoValueMassSquare
#print axioms RKResearch.DIRK14.M5GammaZeroFixedLiteral.fourthMomentFromSquare
