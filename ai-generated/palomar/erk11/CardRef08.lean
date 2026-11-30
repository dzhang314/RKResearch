module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref8 : weight arRef nodeRef 8=some (wIds[8]!) := by decide +kernel
end ERKPhysical.Cards
