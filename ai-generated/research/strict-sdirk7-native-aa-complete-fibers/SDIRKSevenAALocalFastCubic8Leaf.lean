module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataSmall
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataSmall

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic8_compiled : cubicFastPassed spectral101Entry8 fastRecip8 localCubic8=true := by native_decide

#print axioms fastCubic8_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
