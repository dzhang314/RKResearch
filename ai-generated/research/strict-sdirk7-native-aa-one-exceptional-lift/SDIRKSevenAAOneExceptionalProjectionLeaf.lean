module
public import SDIRKSevenAAOneExceptionalData
public meta import SDIRKSevenAAOneExceptionalData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem exceptionProj1_exact : exceptionProjectionPassed exceptionExact1=true := by native_decide
theorem exceptionProj2_exact : exceptionProjectionPassed exceptionExact2=true := by native_decide

#print axioms exceptionProj1_exact
#print axioms exceptionProj2_exact

end RKResearch.Certified.MixedResidue.AAFour
end
