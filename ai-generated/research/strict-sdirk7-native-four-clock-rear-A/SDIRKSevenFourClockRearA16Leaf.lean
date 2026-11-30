module
public import SDIRKSevenFourClockRearA16Data
public meta import SDIRKSevenFourClockRearA16Data

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem rearA16Gap_checked : rearA16Pass rearA16RawGap rearA16WeightGap rearA16NormGap=true := by native_decide
theorem rearA16FrontZ_checked : rearA16Pass rearA16FrontZ rearA16WeightZ rearA16NormZ=true := by native_decide
theorem rearA16FrontATails_checked : rearA16FrontATails=true := by native_decide
theorem rearA16FrontA_checked : rearA16Pass rearA16FrontAConst rearA16WeightA rearA16NormA=true := by native_decide
theorem rearA16Norms_checked : rearA16NormGap≠0 ∧ rearA16NormZ≠0 ∧ rearA16NormA≠0 := by native_decide

#print axioms rearA16Gap_checked
#print axioms rearA16FrontZ_checked
#print axioms rearA16FrontA_checked
#print axioms rearA16Norms_checked
end RKResearch.Certified.MixedResidue.AAFour
end
