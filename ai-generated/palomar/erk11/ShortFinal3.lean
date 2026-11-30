module

public import ShortKernelBase
import all Init.Data.Array.Basic
import all Init.Data.Array.Range

@[expose] public section
namespace ERKShort
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem norm3 : 2^40*off 3<rad.natAbs ∧ 2^20*lip 3<U.natAbs := by decide +kernel
end ERKShort
