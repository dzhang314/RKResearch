module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData3 : adjColumn 3 ∧ sourceGate 3 := by decide +kernel
end ERKPhysical
