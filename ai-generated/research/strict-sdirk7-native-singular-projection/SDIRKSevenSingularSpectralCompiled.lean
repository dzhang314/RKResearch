module
public import SDIRKSevenSingularSpectralActual
public import SDIRKSevenSingularSpectralZLeaf
public import SDIRKSevenSingularSpectralALeaf
public import SDIRKSevenSingularLinearLeaf

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem singularSpectral_checked (front : Bool) : SingularSpectralReplays front := by
  cases front
  · exact ⟨singularProjectionZ_checked,singularGapScaleZ_checked,singularLinearTailZ,
      singularQuarticZ2_checked,singularQuarticZ1_checked,singularQuarticZ0_checked⟩
  · exact ⟨singularProjectionA_checked,singularGapScaleA_checked,singularLinearTailA,
      singularQuarticA2_checked,singularQuarticA1_checked,singularQuarticA0_checked⟩

#print axioms singularSpectral_checked
end RKResearch.Certified.MixedResidue.AAFour
end
