module

public import AuditSDIRK8PrimitiveAPairChain

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain

open IntegerPolyRootReplay IntegerPolyRootReplay.PackedResidueProduct
open IntegerPolyRootReplay.ScaledResidueChain

set_option exponentiation.threshold 1280 in
def badResidue : ZP := add pairOut.residue [(2 : Int)^1280, -1]

def badOut : Value := ⟨pairOut.content, badResidue⟩

def badRows : List Row :=
  [⟨leftOut,leftWitness⟩, ⟨rightOut,rightWitness⟩, ⟨badOut,productWitness⟩]

set_option exponentiation.threshold 1280 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The altered polynomial has the same packed value, but its norm
certificate is rejected. It may not be substituted into the trace. -/
theorem bad_remainder_control :
    packedEq 1280 P leftOut.residue rightOut.residue productQuotient
      (scale productContent badResidue) ∧
    ¬ (coefficientCost P leftOut.residue rightOut.residue productQuotient
      (scale productContent badResidue) < 2^1280) := by
  unfold packedEq
  decide +kernel

set_option exponentiation.threshold 1280 in
theorem bad_remainder_rejected : ¬ traceOK P seeds program badRows := by
  intro h
  have last : rowOK P (.mul 3 4) productWitness leftOut rightOut badOut :=
    h.2.2.1
  exact bad_remainder_control.2 last.2.2

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain
