module
public import SDIRKSevenAAOneExceptionalResidueProgram
public meta import SDIRKSevenAAOneExceptionalResidueProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem exceptionResidue1_exact : exceptionResiduePassed false=true := by native_decide
theorem exceptionResidue2_exact : exceptionResiduePassed true=true := by native_decide

#print axioms exceptionResidue1_exact
#print axioms exceptionResidue2_exact

end RKResearch.Certified.MixedResidue.AAFour
end
