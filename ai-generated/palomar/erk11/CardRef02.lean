module

public import CardLiteral

@[expose] public section
namespace ERKPhysical.Cards
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem wref2 : weight arRef nodeRef 2=some (wIds[2]!) := by decide +kernel
end ERKPhysical.Cards
