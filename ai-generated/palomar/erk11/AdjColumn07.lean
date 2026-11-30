module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData7 : adjColumn 7 ∧ sourceGate 7 := by decide +kernel
end ERKPhysical
