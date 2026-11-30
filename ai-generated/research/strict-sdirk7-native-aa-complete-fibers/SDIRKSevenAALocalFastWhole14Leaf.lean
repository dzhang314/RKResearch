module
public import SDIRKSevenFastResidueProgram
public import SDIRKSevenAAFastResidueData
public import SDIRKSevenAALocalHornerDataD175
public meta import SDIRKSevenFastResidueProgram
public meta import SDIRKSevenAAFastResidueData
public meta import SDIRKSevenAALocalHornerDataD175

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem fastWhole14_compiled : wholeZFastTest spectral101Entry14 fastRecip14 localWholeZ14=true := by native_decide

#print axioms fastWhole14_compiled
end RKResearch.Certified.MixedResidue.AAFour
end
