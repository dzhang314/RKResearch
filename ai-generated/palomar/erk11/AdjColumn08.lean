module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData8 : adjColumn 8 ∧ sourceGate 8 := by decide +kernel
end ERKPhysical
