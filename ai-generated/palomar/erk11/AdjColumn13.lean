module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData13 : adjColumn 13 ∧ sourceGate 13 := by decide +kernel
end ERKPhysical
