module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_2 : cardRefs 0 2=cRefs 0 2 := by decide +kernel
theorem cardAt_0_2 : ev arRef (some (bankNodeIds[0]!)[2]!) (cRefs 0 2)=some (dID 0 2) :=
  by decide +kernel
#print axioms cardPoly_0_2
#print axioms cardAt_0_2

end ERKPhysical.BetaTables
