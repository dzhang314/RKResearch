module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataMedA
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataMedA

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic10_compiled : cubicFastPassed spectral101Entry10 fastRecip10 localCubic10=true := by native_decide

#print axioms fastCubic10_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
