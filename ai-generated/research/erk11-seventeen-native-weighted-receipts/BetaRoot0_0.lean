module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_0 : cardRefs 0 0=cRefs 0 0 := by decide +kernel
theorem cardAt_0_0 : ev arRef (some (bankNodeIds[0]!)[0]!) (cRefs 0 0)=some (dID 0 0) :=
  by decide +kernel
#print axioms cardPoly_0_0
#print axioms cardAt_0_0

end ERKPhysical.BetaTables
