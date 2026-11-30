module
public import SDIRKSevenAASpectral101SampleProgram
public meta import SDIRKSevenAASpectral101SampleProgram

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem res101SmallCompiled : res101Passed0=true := by native_decide
theorem res101MediumCompiled : res101Passed1=true := by native_decide
theorem res101CoeffsCompiled : res101ListPassed=true := by native_decide
theorem res101SampleCompiled : spectral101SamplePassed=true := by native_decide

#print axioms res101SmallCompiled
#print axioms res101MediumCompiled
#print axioms res101CoeffsCompiled
#print axioms res101SampleCompiled

end RKResearch.Certified.MixedResidue.AAFour
end
