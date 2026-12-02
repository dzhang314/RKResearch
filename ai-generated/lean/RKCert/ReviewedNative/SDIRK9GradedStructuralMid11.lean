module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem structuralMid11 : MidAt (fun g => casePaid g=true) 1 1 := by
  unfold MidAt
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
