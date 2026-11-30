module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5OffGridSingleton

open Lean.Grind

variable {R : Type} [CommRing R]

theorem independentAffineZero
    (a₀ a₁ b₀ b₁ t : R)
    (ha : a₀ + a₁*t = 0) (hb : b₀ + b₁*t = 0) :
    a₀*b₁ - a₁*b₀ = 0 := by
  have pa := congrArg (fun x : R => x*b₁) ha
  have pb := congrArg (fun x : R => a₁*x) hb
  grind only

def vandermonde3 (a b c : R) : R := (b-a)*(c-a)*(c-b)

theorem quadraticFourSamples (a b c d f₀ f₁ f₂ : R) :
    let f := fun x : R => f₀ + f₁*x + f₂*x*x;
    -(f a * vandermonde3 b c d) + f b * vandermonde3 a c d
      - f c * vandermonde3 a b d + f d * vandermonde3 a b c = 0 := by
  simp only [vandermonde3]
  grind only

theorem firstLinearQuadraticEliminate (a u delta H beta : R)
    (h₁ : 2*beta*a*delta = beta*a*a - 2*u*H)
    (h₂ : 6*beta*a*a*delta = 2*beta*a*a*a - 6*u*u*H) :
    beta*a*a*a = 6*u*(a-u)*H := by
  have v := congrArg (fun x : R => 3*a*x) h₁
  grind only

theorem earlyQuarticResidueCleared (a b : R) :
    b^4*(5*a-3*b)*(2*b-a) + b^3*(2*a-b)*(3*a*a-5*a*b) =
      6*b^3*(a-b)^3 := by
  grind only

theorem gradeAndDegreeBudget :
    (4:Nat)+1=5 ∧ 5+1=6 ∧ 6+1=7 ∧ 5-4=1 ∧ 6-4=2 ∧ 7-4=3 ∧
    5+4+3+2+1=15 ∧ 15-1=14 ∧ 1+(4-1)=4 ∧ 1+(5-1)=5 ∧
    6*5*4*3*2=720 := by decide

end RKResearch.DIRK14.M5OffGridSingleton

#print axioms RKResearch.DIRK14.M5OffGridSingleton.independentAffineZero
#print axioms RKResearch.DIRK14.M5OffGridSingleton.quadraticFourSamples
#print axioms RKResearch.DIRK14.M5OffGridSingleton.firstLinearQuadraticEliminate
#print axioms RKResearch.DIRK14.M5OffGridSingleton.earlyQuarticResidueCleared
