module

public import AuditSDIRK8PrimitiveMArm

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm
open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

local instance (p : ZP) (env : List Value) (ops : List Op) (rows : List Row) :
    Decidable (traceOK p env ops rows) :=
  traceDecide p env ops rows

set_option exponentiation.threshold 1728 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem prefix_checked : traceOK P prefixEnv CenteredArm.tailPrefix [differenceRow,tripleRow] := by
  decide +kernel

end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveMArm
