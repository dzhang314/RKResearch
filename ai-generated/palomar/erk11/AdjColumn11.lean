module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData11 : adjColumn 11 ∧ sourceGate 11 := by decide +kernel
end ERKPhysical
