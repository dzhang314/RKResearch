module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData4 : adjColumn 4 ∧ sourceGate 4 := by decide +kernel
end ERKPhysical
