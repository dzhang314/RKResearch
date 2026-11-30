module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData1 : adjColumn 1 ∧ sourceGate 1 := by decide +kernel
end ERKPhysical
