module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData12 : adjColumn 12 ∧ sourceGate 12 := by decide +kernel
end ERKPhysical
