module

public import SDIRKSevenAAPrimaryCoeffProgram
public meta import SDIRKSevenAAPrimaryCoeffProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Optional check of the complete integer coefficient equality. -/
theorem primaryCoeffCompiled : primaryCoeffPassed=true := by native_decide

#print axioms primaryCoeffCompiled

end RKResearch.Certified.MixedResidue.AAFour
end
