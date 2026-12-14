module

public import AuditQuadraticFitML

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (part)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem m10 : check testM (part (-17) 4) = true := by decide +kernel
private theorem m11 : check testM (part (-13) 4) = true := by decide +kernel
private theorem m12 : check testM (part (-9) 4) = true := by decide +kernel
private theorem m13 : check testM (part (-5) 4) = true := by decide +kernel
private theorem m14 : check testM (part (-1) 4) = true := by decide +kernel
private theorem m15 : check testM (part 3 4) = true := by decide +kernel
private theorem m16 : check testM (part 7 4) = true := by decide +kernel
private theorem m17 : check testM (part 11 4) = true := by decide +kernel
private theorem m18 : check testM (part 15 4) = true := by decide +kernel
private theorem m19 : check testM (part 19 4) = true := by decide +kernel

theorem paidMMiddle : check testM middleM = true := by
  simp only [middleM, check_append, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19]
  rfl

end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
