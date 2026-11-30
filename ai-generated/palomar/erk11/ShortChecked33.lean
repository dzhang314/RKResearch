module

public import ShortKernelBase
import all Init.Data.Array.Basic
import all Init.Data.Array.Range

@[expose] public section
namespace ERKShort
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem page33 : pageOK 792 24 = true := by decide +kernel
end ERKShort
