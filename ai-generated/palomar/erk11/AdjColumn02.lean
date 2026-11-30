module

public import AdjData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem adjData2 : adjColumn 2 ∧ sourceGate 2 := by decide +kernel
end ERKPhysical
