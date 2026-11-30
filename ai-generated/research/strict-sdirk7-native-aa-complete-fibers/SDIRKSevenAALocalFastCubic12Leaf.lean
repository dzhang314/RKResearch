module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataMedB
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataMedB

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic12_compiled : cubicFastPassed spectral101Entry12 fastRecip12 localCubic12=true := by native_decide

#print axioms fastCubic12_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
