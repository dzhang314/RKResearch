module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData9 : adjColumn 9 ∧ sourceGate 9 := by decide +kernel
end ERKPhysical
