module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_3 : (List.finRange 17).all (fun j=>addOK (sf 3 (j.val+1)) (sf 3 j.val) (af 3 j.val))=true ∧
   (idsB[3]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 3 (j.val+1)) (pf 3 j.val) (idsC[3]!))=true) ∧
   mulOK (tid[3]!) (idsB[3]!) (pf 3 11)=true ∧ addOK (wid[3+1]!) (wid[3]!) (tid[3]!)=true ∧
   sf 3 0=zeroId ∧ sf 3 17=idsC[3]! ∧ pf 3 0=oneId := by decide +kernel
end ERKPhysical
