module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_5 : (List.finRange 17).all (fun j=>addOK (sf 5 (j.val+1)) (sf 5 j.val) (af 5 j.val))=true ∧
   (idsB[5]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 5 (j.val+1)) (pf 5 j.val) (idsC[5]!))=true) ∧
   mulOK (tid[5]!) (idsB[5]!) (pf 5 11)=true ∧ addOK (wid[5+1]!) (wid[5]!) (tid[5]!)=true ∧
   sf 5 0=zeroId ∧ sf 5 17=idsC[5]! ∧ pf 5 0=oneId := by decide +kernel
end ERKPhysical
