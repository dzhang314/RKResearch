module

public import Init

@[expose] public section
namespace RKResearch.ERK10InvariantTwoClockLinearCap
open Lean.Grind
variable {K : Type} [CommRing K]
/-- Three times U(c), less the normalized vanishing primitive constraint. -/
theorem pivot (m n c : K) :
    3*(m*c+n*c^2)-c*(3*m+2*n*c)=n*c^2 := by grind only
/-- D(c)=JD(c)=0 give the normalized relations c²+Ac+B=0,
3c²+4Ac+6B=0.  Eliminate without any canceled denominator here. -/
theorem firstCoeff (c A B : K) :
    (3*c^2+4*A*c+6*B)-6*(c^2+A*c+B) = -c*(3*c+2*A) := by grind only
theorem secondCoeff (c A B : K) :
    2*(c^2+A*c+B)-c*(3*c+2*A)=2*B-c^2 := by grind only
theorem lockedCubic (x c : K) :
    2*x^3-3*c*x^2+c^2*x=x*(x-c)*(2*x-c) := by grind only
theorem lockedPrimitive (x c : K) :
    x^4-2*c*x^3+c^2*x^2=x^2*(x-c)^2 := by grind only
end RKResearch.ERK10InvariantTwoClockLinearCap
#print axioms RKResearch.ERK10InvariantTwoClockLinearCap.pivot
#print axioms RKResearch.ERK10InvariantTwoClockLinearCap.firstCoeff
#print axioms RKResearch.ERK10InvariantTwoClockLinearCap.secondCoeff
#print axioms RKResearch.ERK10InvariantTwoClockLinearCap.lockedCubic
#print axioms RKResearch.ERK10InvariantTwoClockLinearCap.lockedPrimitive
