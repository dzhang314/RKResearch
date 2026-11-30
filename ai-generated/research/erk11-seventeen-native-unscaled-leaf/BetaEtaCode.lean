
module

public import BetaReceiptData
public import CloneClockCode

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 25000
set_option maxHeartbeats 120000

def cloneSourceRef (r : Nat) : Ref :=
  divR arRef (some (((BIDs[r]!)[1]!)[13+r]!)) (some (((BIDs[r+1]!)[0]!)[14+r]!))

theorem etaRef0 : cloneSourceRef 0=some etaIds[0]! := by decide +kernel
theorem etaRef1 : cloneSourceRef 1=some etaIds[1]! := by decide +kernel

theorem etaAlphaReceipt0 : wID 1 1 8=3840 ∧ ((BIDs[1]!)[0]!)[14]! =3840 := by decide +kernel
theorem etaAlphaReceipt1 : wID 2 1 9=4936 ∧ ((BIDs[2]!)[0]!)[15]! =4936 := by decide +kernel

theorem physicalPairTap : (idsA[13]!)[12]! =787 := by decide +kernel

#print axioms etaRef0
#print axioms etaAlphaReceipt1
end ERKPhysical.BetaTables

