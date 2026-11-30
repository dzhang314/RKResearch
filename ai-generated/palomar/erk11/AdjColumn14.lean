module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData14 : adjColumn 14 ∧ sourceGate 14 := by decide +kernel
end ERKPhysical
