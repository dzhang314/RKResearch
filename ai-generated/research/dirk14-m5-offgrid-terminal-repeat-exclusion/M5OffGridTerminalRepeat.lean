module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5OffGridTerminalRepeat

open Lean.Grind

variable {R : Type} [CommRing R]

theorem firstCubicHalfAnchor (a u : R) :
    3*a^4-4*(a+u)*a^3+6*(a*u)*a^2 = a^3*(2*u-a) := by
  grind only

theorem twoPointCleared (γu γv gu gv pu pv : R)
    (h : γu*gu + γv*gv = 0) :
    gv*(γu*pu + γv*pv) = γu*(gv*pu - gu*pv) := by
  have z := congrArg (fun w : R => w*pv) h
  grind only

theorem pairAndOrderBudget :
    (6:Nat)*5/2=15 ∧ 6*5*4*3*2=720 ∧ 15*720=10800 ∧
    1+4=5 ∧ 1+5=6 ∧ 4+5=9 := by decide

end RKResearch.DIRK14.M5OffGridTerminalRepeat

#print axioms RKResearch.DIRK14.M5OffGridTerminalRepeat.firstCubicHalfAnchor
#print axioms RKResearch.DIRK14.M5OffGridTerminalRepeat.twoPointCleared
