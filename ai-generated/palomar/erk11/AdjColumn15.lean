module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData15 : adjColumn 15 ∧ sourceGate 15 := by decide +kernel
end ERKPhysical
