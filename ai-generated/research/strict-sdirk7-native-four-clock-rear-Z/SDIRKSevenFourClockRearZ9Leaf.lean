module
public import SDIRKSevenFourClockRearZ9Data
public meta import SDIRKSevenFourClockRearZ9Data
@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem rearZ9Tail_checked : rearZ9TailPassed=true := by native_decide
theorem rearZ9Unit_checked : rearZ9UnitPassed rearZ9Weight rearZ9Norm=true := by native_decide
theorem rearZ9Norm_checked : rearZ9Norm≠0 := by native_decide

#print axioms rearZ9Tail_checked
#print axioms rearZ9Unit_checked
#print axioms rearZ9Norm_checked
end RKResearch.Certified.MixedResidue.AAFour
end
