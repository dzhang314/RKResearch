module
public import SDIRKSevenFourClockFinalGData
public meta import SDIRKSevenFourClockFinalGData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fourGTail_checked : fourGTailPassed=true := by native_decide
theorem fourGUnit_checked : fourGUnitPassed fourGUnitInverse fourGUnitNorm=true := by native_decide
theorem fourGNorm_checked : fourGUnitNorm≠0 := by native_decide

#print axioms fourGTail_checked
#print axioms fourGUnit_checked
#print axioms fourGNorm_checked
end RKResearch.Certified.MixedResidue.AAFour
end
