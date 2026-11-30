module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData0 : adjColumn 0 ∧ sourceGate 0 := by decide +kernel
end ERKPhysical
