module
public import SDIRKSevenAACubicResidueProgram
public meta import SDIRKSevenAACubicResidueProgram

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem cubicWitness0_compiled : cubicWitnessPassed spectral101Entry0 cubicWitness0=true := by native_decide
theorem cubicWitness1_compiled : cubicWitnessPassed spectral101Entry1 cubicWitness1=true := by native_decide

#print axioms cubicWitness0_compiled
#print axioms cubicWitness1_compiled

end RKResearch.Certified.MixedResidue.AAFour
end
