module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantFixedPrefix

open Lean.Grind

variable {R : Type} [CommRing R]

theorem clearedErrorComparison (x w a b c u v : R)
    (h₁ : u=-(a*x*w)) (h₂ : v=-(x*(b+c*x)*w)) :
    a*v=(b+c*x)*u := by
  grind only

theorem determinantLinearCombination
    (a b c u v w m n : R) :
    u*(b*v*((m+n*c)*w)-(m+n*b)*v*(c*w))
      - (a*u)*(v*((m+n*c)*w)-(m+n*b)*v*w)
      + ((m+n*a)*u)*(v*(c*w)-(b*v)*w)=0 := by
  grind only

theorem firstPivotSquare (x d u : R) :
    x*(d*u)-d*(x*u)-d*(d*u)=-(d*d)*u := by
  grind only

theorem paidDegrees :
    (3:Nat)+1=4 ∧ 4+1=5 ∧ 4+2=6 ∧ 5+2=7 ∧
    6*5*4/6=20 ∧ 6*5*4*3/6=60 := by decide

end RKResearch.DIRK14.M5InvariantFixedPrefix

#print axioms RKResearch.DIRK14.M5InvariantFixedPrefix.clearedErrorComparison
#print axioms RKResearch.DIRK14.M5InvariantFixedPrefix.determinantLinearCombination
#print axioms RKResearch.DIRK14.M5InvariantFixedPrefix.firstPivotSquare
