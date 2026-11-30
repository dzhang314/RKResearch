module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_8 : (List.finRange 17).all (fun j=>addOK (sf 8 (j.val+1)) (sf 8 j.val) (af 8 j.val))=true ∧
   (idsB[8]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 8 (j.val+1)) (pf 8 j.val) (idsC[8]!))=true) ∧
   mulOK (tid[8]!) (idsB[8]!) (pf 8 11)=true ∧ addOK (wid[8+1]!) (wid[8]!) (tid[8]!)=true ∧
   sf 8 0=zeroId ∧ sf 8 17=idsC[8]! ∧ pf 8 0=oneId := by decide +kernel
end ERKPhysical
