module
public import SDIRKSevenVisibleGhostExactData
public meta import SDIRKSevenVisibleGhostExactData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem ghostExact0_passed : ghostLivePassed 0 ghostExact0=true := by native_decide
theorem ghostExact1_passed : ghostLivePassed 1 ghostExact1=true := by native_decide
theorem ghostExact2_passed : ghostLivePassed 2 ghostExact2=true := by native_decide
theorem ghostExact3_passed : ghostPurePassed ghostExact3=true := by native_decide

#print axioms ghostExact0_passed
#print axioms ghostExact1_passed
#print axioms ghostExact2_passed
#print axioms ghostExact3_passed
end RKResearch.Certified.MixedResidue.AAFour
end
