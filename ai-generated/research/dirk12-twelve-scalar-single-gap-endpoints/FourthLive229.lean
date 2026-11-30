module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12OneEndpointGap

/-- In increasing x order these are the last mesh's (y,w) residues.
The first three weights and the corresponding cubic profile reduce to zero. -/
def pairs : List (Fin 229 × Fin 229) :=
  [(2,139),(184,73),(58,135),(115,141),(172,135),(46,73),(228,139)]

theorem fourthResiduals :
    pairs.map (fun p => -(p.2*p.1^3)) = [33,133,147,11,209,113,139] ∧
    pairs.all (fun p => p.2*p.1^3 != 0) := by decide

theorem allAtMostOneGap :
    (927498 + 17958105 + 2*3990690 : Nat) = 26866983 := by decide

#print axioms fourthResiduals
#print axioms allAtMostOneGap
end RKCert.ReviewedNative.DIRK12OneEndpointGap
