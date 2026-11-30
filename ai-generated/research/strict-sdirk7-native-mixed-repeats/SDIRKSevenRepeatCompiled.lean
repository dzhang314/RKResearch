module

public import SDIRKSevenRepeatData
public meta import SDIRKSevenRepeatData

@[expose] public section

/-! # Optional compiler-backed check of the one literal finite Boolean -/
namespace RKResearch.Certified.MixedResidue

theorem repeatCompiledReceipt : repeatPassed=true := by native_decide

#print axioms repeatCompiledReceipt

end RKResearch.Certified.MixedResidue
end
