module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_1 : (List.finRange 17).all (fun j=>addOK (sf 1 (j.val+1)) (sf 1 j.val) (af 1 j.val))=true ∧
   (idsB[1]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 1 (j.val+1)) (pf 1 j.val) (idsC[1]!))=true) ∧
   mulOK (tid[1]!) (idsB[1]!) (pf 1 11)=true ∧ addOK (wid[1+1]!) (wid[1]!) (tid[1]!)=true ∧
   sf 1 0=zeroId ∧ sf 1 17=idsC[1]! ∧ pf 1 0=oneId := by decide +kernel
end ERKPhysical
