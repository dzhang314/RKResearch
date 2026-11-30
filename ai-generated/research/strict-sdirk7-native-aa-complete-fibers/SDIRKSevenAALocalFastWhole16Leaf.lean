module
public import SDIRKSevenFastResidueProgram
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataD1012
public meta import SDIRKSevenFastResidueProgram
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataD1012

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastWhole16_compiled : wholeZFastTest spectral101Entry16 fastRecip16 localWholeZ16=true := by native_decide

#print axioms fastWhole16_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
