module
public import SDIRKSevenFastResidueProgram
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataD283
public meta import SDIRKSevenFastResidueProgram
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataD283

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastWhole15_compiled : wholeZFastTest spectral101Entry15 fastRecip15 localWholeZ15=true := by native_decide

#print axioms fastWhole15_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
