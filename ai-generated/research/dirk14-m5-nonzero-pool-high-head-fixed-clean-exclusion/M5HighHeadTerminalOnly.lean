module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadTerminalOnly

open Lean.Grind

variable {R : Type} [CommRing R]

theorem squareNumericalReadAlgebra (v w u P x : R)
    (h : v=w+u) (sq : v*v=w*P+x) :
    w*w-P*w=x-2*w*u-u*u := by
  grind only

theorem anchoredTerminalMultiplier (y a b θ : R)
    (h : y=0 ∨ y=a ∨ y=b ∨ θ=0) :
    y*(y-a)*(y-b)*θ=0 := by
  grind only

theorem cubicDifferencesRefund (y a b θ : R) :
    y^3*θ-y*(y-a)*(y-b)*θ=(a+b)*(y^2*θ)-a*b*(y*θ) := by
  grind only

theorem fourAxesElevenHeads (w v q a : Nat)
    (rank : 17=2+w+a) (axes : 4≤a) (poles : 11≤q)
    (same : q=v) (leHead : v≤w) :
    w=11 ∧ v=11 ∧ q=11 ∧ a=4 := by
  omega

end RKResearch.DIRK14.M5HighHeadTerminalOnly

#print axioms RKResearch.DIRK14.M5HighHeadTerminalOnly.squareNumericalReadAlgebra
#print axioms RKResearch.DIRK14.M5HighHeadTerminalOnly.anchoredTerminalMultiplier
#print axioms RKResearch.DIRK14.M5HighHeadTerminalOnly.fourAxesElevenHeads
