module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh Donor
set_option maxRecDepth 180000
set_option maxHeartbeats 0


theorem pool_0_5_0 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 0 5 (0+k)=some (wID 0 5 (0+k))))=true :=
  by decide +kernel
#print axioms pool_0_5_0

theorem pool_0_5_3 :
    (List.range 3).all (fun k=>decide (rootedBetaPool 0 5 (3+k)=some (wID 0 5 (3+k))))=true :=
  by decide +kernel
#print axioms pool_0_5_3

theorem pool_0_5_6 :
    (List.range 2).all (fun k=>decide (rootedBetaPool 0 5 (6+k)=some (wID 0 5 (6+k))))=true :=
  by decide +kernel
#print axioms pool_0_5_6

end ERKPhysical.BetaTables
