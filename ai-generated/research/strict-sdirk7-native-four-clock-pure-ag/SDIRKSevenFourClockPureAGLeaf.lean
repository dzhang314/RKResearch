module
public import SDIRKSevenFourClockPureAGData
public meta import SDIRKSevenFourClockPureAGData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem pureAGChecked : fourClockPureAGPass pureAGExact=true := by native_decide

#print axioms pureAGChecked
end RKResearch.Certified.MixedResidue.AAFour
end
