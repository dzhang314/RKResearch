module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData6 : adjColumn 6 ∧ sourceGate 6 := by decide +kernel
end ERKPhysical
