module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4InvisibleTail

open Lean.Grind
variable {K : Type} [CommRing K]

theorem doublePole (x r G S Q : K) :
    (x-r)^2*G+((x-r)*S)*((x-r)*Q)=(x-r)^2*(G+S*Q) := by grind only

theorem clearedLastTap (a u : K) :
    a^2*(2*a-3*u)+a^3=3*(a-u)*a^2 ∧
    a^3*(2*a-3*u)+u*a^3=2*(a-u)*a^3 := by
  constructor <;> grind only

theorem literalCounts :
    (19-1:Nat)=8+9+1 ∧ (19-16:Nat)=1+2 ∧ (19-18:Nat)=1 := by decide

end RKResearch.DIRK14.M4InvisibleTail

#print axioms RKResearch.DIRK14.M4InvisibleTail.doublePole
#print axioms RKResearch.DIRK14.M4InvisibleTail.clearedLastTap
