module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh Donor
set_option maxRecDepth 180000
set_option maxHeartbeats 0


theorem pool_0_1_0 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 0 1 (0+k)=some (wID 0 1 (0+k))))=true :=
  by decide +kernel
#print axioms pool_0_1_0

theorem pool_0_1_3 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 0 1 (3+k)=some (wID 0 1 (3+k))))=true :=
  by decide +kernel
#print axioms pool_0_1_3

theorem pool_0_1_6 :
    (List.range 2).all (fun k=>decide (rootedBetaPool 0 1 (6+k)=some (wID 0 1 (6+k))))=true :=
  by decide +kernel
#print axioms pool_0_1_6

end ERKPhysical.BetaTables
