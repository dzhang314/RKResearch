module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem structuralSrc9 : SourceAt (fun g => casePaid g=true) 9 := by
  unfold SourceAt
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
