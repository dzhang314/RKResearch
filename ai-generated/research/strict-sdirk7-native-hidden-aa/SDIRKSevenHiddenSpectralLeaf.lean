module
public import SDIRKSevenHiddenSpectralData
public meta import SDIRKSevenHiddenSpectralData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem hiddenASpectralChecked : hiddenASpectralPassed exactHiddenASpectral=true := by native_decide

#print axioms hiddenASpectralChecked
end RKResearch.Certified.MixedResidue.AAFour
end
