module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref6 : weight arRef nodeRef 6=some (wIds[6]!) := by decide +kernel
end ERKPhysical.Cards
