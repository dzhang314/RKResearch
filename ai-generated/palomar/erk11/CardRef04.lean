module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref4 : weight arRef nodeRef 4=some (wIds[4]!) := by decide +kernel
end ERKPhysical.Cards
