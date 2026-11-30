module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref7 : weight arRef nodeRef 7=some (wIds[7]!) := by decide +kernel
end ERKPhysical.Cards
