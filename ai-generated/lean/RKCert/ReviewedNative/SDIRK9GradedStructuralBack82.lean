module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem structuralBack82 : BackAt (fun g => casePaid g=true) 8 2 := by
  unfold BackAt
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
