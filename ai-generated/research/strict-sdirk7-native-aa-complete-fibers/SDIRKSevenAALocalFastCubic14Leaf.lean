module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataD175
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataD175

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic14_compiled : cubicFastPassed spectral101Entry14 fastRecip14 localCubic14=true := by native_decide

#print axioms fastCubic14_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
