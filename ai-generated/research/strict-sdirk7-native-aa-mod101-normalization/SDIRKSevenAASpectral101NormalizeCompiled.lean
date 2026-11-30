module
public import SDIRKSevenAASpectral101Normalize
public import SDIRKSevenAASpectral101CompiledSmall
public import SDIRKSevenAASpectral101CompiledLargeCacheCheck
public import SDIRKSevenAASpectral101CompiledLargeFront
public import SDIRKSevenAASpectral101CompiledLargeRearLow
public import SDIRKSevenAASpectral101CompiledLargeRearHigh
public import SDIRKSevenAASpectral101CompiledLargeRearCombine
public import SDIRKSevenAASpectral101CompiledLargeUnits

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open Polynomial

/-- Collect six independently bounded compiler checks, not a single
long evaluation of the degree-1012 factor. -/
theorem res101WideCompiled : res101WidePassed=true := by
  simp only [res101WidePassed,res101LargeCacheCheckCompiled,res101LargeFrontCompiled,
    res101LargeRearLowCompiled,res101LargeRearHighCompiled,res101LargeRearCombineCompiled,
    res101LargeUnitsCompiled,Bool.and_self]

/-- Optional compiled arithmetic. The already established exact G
cancellation is still separately explicit. -/
theorem aa_stripped_mod101_normalized (strip : aaJointStrip∣aaJointResultant) :
    ∃ c : Mod101,c≠0 ∧ bar101 aaJointQuotient=C c*spectral101Polynomial :=
  aa_stripped_mod101_normalized_of_replays strip res101SmallCompiled res101MediumCompiled
    res101WideCompiled res101SampleCompiled

#print axioms aa_stripped_mod101_normalized

end RKResearch.Certified.MixedResidue.AAFour
end
