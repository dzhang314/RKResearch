module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataMedB
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataMedB

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic13_compiled : cubicFastPassed spectral101Entry13 fastRecip13 localCubic13=true := by native_decide

#print axioms fastCubic13_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
