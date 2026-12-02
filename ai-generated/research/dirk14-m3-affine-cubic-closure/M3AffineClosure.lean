module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M3AffineClosure

open Lean.Grind
variable {K : Type} [CommRing K]

theorem nodalPrimitiveAtFirst (a : K) :
    2*a^3-3*a*a^2 = -(a^3) := by grind only

theorem clearedCausalWeights (a b m : K) :
    m*(a-b)+m*b-m*a=0 ∧
    (m*b)*a+(-m*a)*b=0 ∧
    (m*b)*a^2+(-m*a)*b^2= -m*(a*b*(b-a)) := by
  constructor
  · grind only
  constructor <;> grind only

theorem exactDegreeFourRootFactor (c0 c1 c2 c3 c4 x t : K) :
    (c0+c1*x+c2*x^2+c3*x^3+c4*x^4) -
    (c0+c1*t+c2*t^2+c3*t^3+c4*t^4) =
      (x-t)*(c1+c2*(x+t)+c3*(x^2+x*t+t^2)+c4*(x^3+x^2*t+x*t^2+t^3)) := by
  grind only

theorem actualHighestRead : (3+3+1:Nat)=7 := by decide

end RKResearch.DIRK14.M3AffineClosure

#print axioms RKResearch.DIRK14.M3AffineClosure.clearedCausalWeights
#print axioms RKResearch.DIRK14.M3AffineClosure.exactDegreeFourRootFactor
