module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem structuralSrc7 : SourceAt (fun g => casePaid g=true) 7 := by
  unfold SourceAt
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
