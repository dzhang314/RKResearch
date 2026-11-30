module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_4 : cardRefs 0 4=cRefs 0 4 := by decide +kernel
theorem cardAt_0_4 : ev arRef (some (bankNodeIds[0]!)[4]!) (cRefs 0 4)=some (dID 0 4) :=
  by decide +kernel
#print axioms cardPoly_0_4
#print axioms cardAt_0_4

end ERKPhysical.BetaTables
