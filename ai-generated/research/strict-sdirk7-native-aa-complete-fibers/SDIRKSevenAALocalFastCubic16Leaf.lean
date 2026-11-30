module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataD1012
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataD1012

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic16_compiled : cubicFastPassed spectral101Entry16 fastRecip16 localCubic16=true := by native_decide

#print axioms fastCubic16_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
