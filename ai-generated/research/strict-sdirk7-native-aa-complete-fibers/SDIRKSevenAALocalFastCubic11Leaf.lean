module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataMedA
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataMedA

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic11_compiled : cubicFastPassed spectral101Entry11 fastRecip11 localCubic11=true := by native_decide

#print axioms fastCubic11_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
