module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.CausalShadow

open Lean.Grind
variable {K : Type} [CommRing K]

theorem calibratedValue (a w we : K) :
    -we*a+w*a=a*(w-we) := by grind only

theorem clearedOrdinarySigned
    (we wl be bl beta qe ql q qw : K)
    (bSum : be+bl=beta) (bRead : we*be+wl*bl=0)
    (qSum : qe+ql=q) (qRead : we*qe+wl*ql=qw) :
    (wl-we)*bl= -(we*beta) ∧
    (wl-we)*ql=qw-we*q ∧
    beta*ql*we=bl*(we*q-qw) := by
  constructor
  · grind only
  · constructor <;> grind only

end RKResearch.DIRK14.M5.CausalShadow

#print axioms RKResearch.DIRK14.M5.CausalShadow.calibratedValue
#print axioms RKResearch.DIRK14.M5.CausalShadow.clearedOrdinarySigned
