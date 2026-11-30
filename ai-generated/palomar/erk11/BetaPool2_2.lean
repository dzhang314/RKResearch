module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh Donor
set_option maxRecDepth 180000
set_option maxHeartbeats 0


theorem pool_2_2_0 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 2 2 (0+k)=some (wID 2 2 (0+k))))=true :=
  by decide +kernel
#print axioms pool_2_2_0

theorem pool_2_2_3 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 2 2 (3+k)=some (wID 2 2 (3+k))))=true :=
  by decide +kernel
#print axioms pool_2_2_3

theorem pool_2_2_6 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 2 2 (6+k)=some (wID 2 2 (6+k))))=true :=
  by decide +kernel
#print axioms pool_2_2_6

theorem pool_2_2_9 :
    (List.range 1).all (fun k=>decide (rootedBetaPool 2 2 (9+k)=some (wID 2 2 (9+k))))=true :=
  by decide +kernel
#print axioms pool_2_2_9

end ERKPhysical.BetaTables
