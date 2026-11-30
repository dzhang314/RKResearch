module
public import SDIRKSevenAAPowerJetData
public meta import SDIRKSevenAAPowerJetData

public section
namespace RKResearch.Certified.MixedResidue.AAFour

theorem hensel1CompiledReceipt : hensel1Passed=true := by native_decide
theorem hensel4CompiledReceipt : hensel4Passed=true := by native_decide
theorem hensel0CompiledReceipt : hensel0Passed=true := by native_decide

#print axioms hensel1CompiledReceipt
#print axioms hensel4CompiledReceipt
#print axioms hensel0CompiledReceipt

end RKResearch.Certified.MixedResidue.AAFour
end
