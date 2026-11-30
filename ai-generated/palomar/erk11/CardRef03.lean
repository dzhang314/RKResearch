module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref3 : weight arRef nodeRef 3=some (wIds[3]!) := by decide +kernel
end ERKPhysical.Cards
