module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData5 : adjColumn 5 ∧ sourceGate 5 := by decide +kernel
end ERKPhysical
