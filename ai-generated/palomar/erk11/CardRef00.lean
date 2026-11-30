module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref0 : weight arRef nodeRef 0=some (wIds[0]!) := by decide +kernel
end ERKPhysical.Cards
