module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4RootedExtra

open Lean.Grind

variable {R : Type} [CommRing R]

theorem terminalAmplitudeDifference (g s u w p : R)
    (literal : g+s*w+u=0) (rooted : g+s*p=0) :
    s*(w-p) = -u := by grind only

theorem constantHeadQuotientRead (p u w q1 qw : R)
    (amp : w=p*q1-u) (pure : u=0) (read : qw=w) :
    qw=p*q1 := by grind only

theorem totalHeadCount : (6:Nat)+1=7 ∧ 7-1>4 := by decide

end RKResearch.DIRK14.M4RootedExtra

#print axioms RKResearch.DIRK14.M4RootedExtra.terminalAmplitudeDifference
#print axioms RKResearch.DIRK14.M4RootedExtra.constantHeadQuotientRead
