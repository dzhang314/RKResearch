module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem structuralLow1 : LowAt (fun g => casePaid g=true) 1 := by
  unfold LowAt
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
