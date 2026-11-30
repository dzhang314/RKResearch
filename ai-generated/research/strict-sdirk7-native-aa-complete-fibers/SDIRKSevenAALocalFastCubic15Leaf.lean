module
public import SDIRKSevenAACubicWithOps
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataD283
public meta import SDIRKSevenAACubicWithOps
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataD283

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastCubic15_compiled : cubicFastPassed spectral101Entry15 fastRecip15 localCubic15=true := by native_decide

#print axioms fastCubic15_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
