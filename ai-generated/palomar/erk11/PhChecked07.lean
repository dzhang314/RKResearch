module

public import PhGuardBase

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem g7 : pageOK 700 100=true := by decide +kernel
end ERKPhysical
