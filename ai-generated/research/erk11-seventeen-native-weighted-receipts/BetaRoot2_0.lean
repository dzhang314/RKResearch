module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_0 : cardRefs 2 0=cRefs 2 0 := by decide +kernel
theorem cardAt_2_0 : ev arRef (some (bankNodeIds[2]!)[0]!) (cRefs 2 0)=some (dID 2 0) :=
  by decide +kernel
#print axioms cardPoly_2_0
#print axioms cardAt_2_0

end ERKPhysical.BetaTables
