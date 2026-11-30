module

public import SDIRKSevenAASecondaryHActual
public import SDIRKSevenAASecondaryHCompiled
public import SDIRKSevenAASecondaryDCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border

variable {K : Type*} [Field K] [CharZero K]

/-- Optional inference with just the two named arithmetic compiler leaves. -/
theorem actual_AA_H_or_leader_zero {z u v : K} (point : AAAlgebraicPoint z u v) :
    aaQLeader z=0 ∨ aaProjectionH z (u+v)=0 :=
  aa_actual_H_or_leader_zero_of_literal_receipts secondaryDCompiledReceipt secondaryHCompiledReceipt point

#print axioms actual_AA_H_or_leader_zero

end RKResearch.Certified.MixedResidue.AAFour
end
