module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4FirstCleanChronology

open Lean.Grind

def lobattoDerivative : List Int := [1,-27,225,-825,1485,-1287,429]

def jacobiCoeff (j : Nat) : Int :=
  let z : Int := j
  (z+1)*(z+2)*lobattoDerivative[j+1]! + (54-z*(z+3))*lobattoDerivative[j]!

theorem jacobiCoefficientCheck :
    (List.range 7).map jacobiCoeff = List.replicate 7 0 := by decide

variable {R : Type} [CommRing R]

theorem pairedJacobiNumerator (r : R) :
    (4*r-2)+2*(1-r)=2*r := by grind only

theorem simplePoleSlope (r b ell : R)
    (h : ell*(1-r)*b= -(1-r)*b) :
    (1+ell)*(1-r)*b=0 := by grind only

theorem pencilResidueSplit (x r : R) :
    1-x=(1-r)-(x-r) := by grind only

end RKResearch.DIRK14.M4FirstCleanChronology

#print axioms RKResearch.DIRK14.M4FirstCleanChronology.jacobiCoefficientCheck
#print axioms RKResearch.DIRK14.M4FirstCleanChronology.simplePoleSlope
