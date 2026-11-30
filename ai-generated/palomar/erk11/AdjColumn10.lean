module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData10 : adjColumn 10 ∧ sourceGate 10 := by decide +kernel
end ERKPhysical
