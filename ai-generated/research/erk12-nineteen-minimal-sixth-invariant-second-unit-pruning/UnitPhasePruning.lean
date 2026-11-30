module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.UnitPhasePruning

theorem oneVaryingFactor (a b total : Nat)
    (rootCap : total ≤ 11) (included : a+b ≤ total) :
    a ≤ 5 ∨ b ≤ 5 := by omega

theorem childGradeCap (a p : Nat) (child : a < p) (order : p ≤ 11) :
    a ≤ 10 := by omega

theorem supportCopy (k j receiver : Nat) (invariantClockCopy : k < j)
    (origTap : j < receiver) : k < receiver := by omega

theorem constantFactorCommutes (c s j k m : Int) :
    c*s + m*(c*j-c*k) = c*(s+m*(j-k)) := by grind

theorem zeroOutputFromShear (b bₛ m : Int) (matchRead : b = bₛ*m) :
    b-bₛ*m = 0 := by omega

end RKCert.Research.ERK12.UnitPhasePruning
