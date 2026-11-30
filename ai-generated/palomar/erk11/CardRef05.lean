module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref5 : weight arRef nodeRef 5=some (wIds[5]!) := by decide +kernel
end ERKPhysical.Cards
