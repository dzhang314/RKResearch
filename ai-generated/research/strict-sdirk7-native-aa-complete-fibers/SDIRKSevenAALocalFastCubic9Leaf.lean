module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataMedA
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataMedA

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic9_compiled : cubicFastPassed spectral101Entry9 fastRecip9 localCubic9=true := by native_decide

#print axioms fastCubic9_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
