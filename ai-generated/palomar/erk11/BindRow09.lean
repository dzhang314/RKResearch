module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_9 : (List.finRange 17).all (fun j=>addOK (sf 9 (j.val+1)) (sf 9 j.val) (af 9 j.val))=true ∧
   (idsB[9]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 9 (j.val+1)) (pf 9 j.val) (idsC[9]!))=true) ∧
   mulOK (tid[9]!) (idsB[9]!) (pf 9 11)=true ∧ addOK (wid[9+1]!) (wid[9]!) (tid[9]!)=true ∧
   sf 9 0=zeroId ∧ sf 9 17=idsC[9]! ∧ pf 9 0=oneId := by decide +kernel
end ERKPhysical
