module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataSmall
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataSmall

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic7_compiled : cubicFastPassed spectral101Entry7 fastRecip7 localCubic7=true := by native_decide

#print axioms fastCubic7_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
