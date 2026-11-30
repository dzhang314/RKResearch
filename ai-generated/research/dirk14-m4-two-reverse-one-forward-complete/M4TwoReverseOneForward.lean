module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4TwoReverseOneForward

open Lean.Grind
variable {K : Type} [CommRing K]

theorem unitTraceCancellation (s t a b beta : K)
    (hu : s+t=beta) (hw : s*a+t*b=0) (p q : K) :
    s*(p+q*a)+t*(p+q*b)=beta*p := by grind only

theorem terminalFactoring (x theta G S Q : K) :
    (x-theta)^2*G + S*((x-theta)*Q)
       =(x-theta)*((x-theta)*G+S*Q) := by grind only

theorem traceDimensions :
    (19-16:Nat)=2+1 ∧ (19-15:Nat)=2+2 ∧ (19-14:Nat)=2+3 ∧
    (6-2:Nat)=4 ∧ (8+5:Nat)=13 ∧ (9+4:Nat)=13 := by decide

theorem projectionCaps :
    [2,3,4].map (fun d : Nat => d-1)=[1,2,3] ∧
    (5+1:Nat)=6 ∧ (6+1:Nat)=7 := by decide

end RKResearch.DIRK14.M4TwoReverseOneForward

#print axioms RKResearch.DIRK14.M4TwoReverseOneForward.unitTraceCancellation
#print axioms RKResearch.DIRK14.M4TwoReverseOneForward.terminalFactoring
