module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.PrefixRatios

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Two actually shared polynomial factors cancel at a paid weighted
node without supposing the stage's ordinary weight has any sign. -/
theorem quotient (rho core l q i4 i5 : K)
    (h4 : l*core=rho*i4) (h5 : q*core=rho*i5) :
    rho*(l*i5-q*i4)=0 := by
  calc
    _ = l*(rho*i5)-q*(rho*i4) := by grind only
    _ = _ := by rw [←h4, ←h5]; grind only

/-- Evaluation of the single extra source contributes the same
one-node discrepancy to the two gauged moments. -/
theorem extraPoint (e d first second : K)
    (h0 : first=d) (h1 : second=e*d) (hz : d=0) :
    first=0 ∧ second=0 := by
  constructor
  · rw [h0,hz]
  · rw [h1,hz]; grind only

end RKResearch.DIRK14.M5.PrefixRatios

#print axioms RKResearch.DIRK14.M5.PrefixRatios.quotient
#print axioms RKResearch.DIRK14.M5.PrefixRatios.extraPoint
