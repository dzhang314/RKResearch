module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref9 : weight arRef nodeRef 9=some (wIds[9]!) := by decide +kernel
end ERKPhysical.Cards
