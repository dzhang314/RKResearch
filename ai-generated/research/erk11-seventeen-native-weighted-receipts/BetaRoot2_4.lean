module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_4 : cardRefs 2 4=cRefs 2 4 := by decide +kernel
theorem cardAt_2_4 : ev arRef (some (bankNodeIds[2]!)[4]!) (cRefs 2 4)=some (dID 2 4) :=
  by decide +kernel
#print axioms cardPoly_2_4
#print axioms cardAt_2_4

end ERKPhysical.BetaTables
