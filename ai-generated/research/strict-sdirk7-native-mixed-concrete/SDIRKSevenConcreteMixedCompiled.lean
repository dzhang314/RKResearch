module

public import SDIRKSevenConcreteMixedData
public meta import SDIRKSevenConcreteMixedData

@[expose] public section

/-! # Compiler-backed replay of the concrete finite fixture

This file deliberately isolates the sole native-decide axiom. The exact
soundness proof takes the Boolean receipt as a theorem argument, and
does not call the compiler or reduce the unknown tableau.
-/
namespace RKResearch.Certified.MixedResidue

theorem compiledLiteralReceipt : allPassed=true := by native_decide

#print axioms compiledLiteralReceipt

end RKResearch.Certified.MixedResidue
end
