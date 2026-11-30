module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh Donor
set_option maxRecDepth 180000
set_option maxHeartbeats 0


theorem pool_2_3_0 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 2 3 (0+k)=some (wID 2 3 (0+k))))=true :=
  by decide +kernel
#print axioms pool_2_3_0

theorem pool_2_3_3 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 2 3 (3+k)=some (wID 2 3 (3+k))))=true :=
  by decide +kernel
#print axioms pool_2_3_3

theorem pool_2_3_6 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 2 3 (6+k)=some (wID 2 3 (6+k))))=true :=
  by decide +kernel
#print axioms pool_2_3_6

theorem pool_2_3_9 :
    (List.range 1).all (fun k=>decide (rootedBetaPool 2 3 (9+k)=some (wID 2 3 (9+k))))=true :=
  by decide +kernel
#print axioms pool_2_3_9

end ERKPhysical.BetaTables
