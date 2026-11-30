module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_14 : (List.finRange 17).all (fun j=>addOK (sf 14 (j.val+1)) (sf 14 j.val) (af 14 j.val))=true ∧
   (idsB[14]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 14 (j.val+1)) (pf 14 j.val) (idsC[14]!))=true) ∧
   mulOK (tid[14]!) (idsB[14]!) (pf 14 11)=true ∧ addOK (wid[14+1]!) (wid[14]!) (tid[14]!)=true ∧
   sf 14 0=zeroId ∧ sf 14 17=idsC[14]! ∧ pf 14 0=oneId := by decide +kernel
end ERKPhysical
