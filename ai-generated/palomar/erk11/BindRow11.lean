module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_11 : (List.finRange 17).all (fun j=>addOK (sf 11 (j.val+1)) (sf 11 j.val) (af 11 j.val))=true ∧
   (idsB[11]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 11 (j.val+1)) (pf 11 j.val) (idsC[11]!))=true) ∧
   mulOK (tid[11]!) (idsB[11]!) (pf 11 11)=true ∧ addOK (wid[11+1]!) (wid[11]!) (tid[11]!)=true ∧
   sf 11 0=zeroId ∧ sf 11 17=idsC[11]! ∧ pf 11 0=oneId := by decide +kernel
end ERKPhysical
