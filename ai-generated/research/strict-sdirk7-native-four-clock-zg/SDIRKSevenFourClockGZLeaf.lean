module
public import SDIRKSevenFourClockGZData
public meta import SDIRKSevenFourClockGZData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fourClockGZChecked : fourClockGZPass fourClockGZExact=true := by native_decide

#print axioms fourClockGZChecked
end RKResearch.Certified.MixedResidue.AAFour
end
