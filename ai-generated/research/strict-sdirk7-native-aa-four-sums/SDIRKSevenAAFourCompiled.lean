module

public import SDIRKSevenAAFourFiniteProgram
public meta import SDIRKSevenAAFourFiniteProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Optional compiler-backed verification of eight whole-quotient products. -/
theorem fourCompiledReceipt : fourPassed=true := by native_decide

#print axioms fourCompiledReceipt

end RKResearch.Certified.MixedResidue.AAFour
end
