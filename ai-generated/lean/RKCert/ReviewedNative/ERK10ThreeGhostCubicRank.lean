module

public import Init

@[expose] public section
namespace RKResearch.ERK10ThreeGhostCubicRank
open Lean.Grind
variable {K : Type} [CommRing K]
def L (b : K) : K := 42*b^4-84*b^3+56*b^2-14*b+1
def P (b : K) : K := 504*b^3-686*b^2+259*b-24
/-- Sixty times the integral from 0 to b of the polynomial divided
difference (H(X)-H(b))/(X-b), minus its cubic remainder. -/
theorem remainder (b : K) :
    2*b*(2877*b^4-5250*b^3+3080*b^2-630*b+30)-P b =
      (137*b+24)*L b := by unfold L P; grind only
theorem noCommon (b : K) :
    -7*(3816*b^2-3754*b+721)*L b +
     2*(1113*b^3-1806*b^2+854*b-108)*P b=137 := by unfold L P; grind only
end RKResearch.ERK10ThreeGhostCubicRank
#print axioms RKResearch.ERK10ThreeGhostCubicRank.noCommon
