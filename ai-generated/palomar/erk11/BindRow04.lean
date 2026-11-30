module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_4 : (List.finRange 17).all (fun j=>addOK (sf 4 (j.val+1)) (sf 4 j.val) (af 4 j.val))=true ∧
   (idsB[4]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 4 (j.val+1)) (pf 4 j.val) (idsC[4]!))=true) ∧
   mulOK (tid[4]!) (idsB[4]!) (pf 4 11)=true ∧ addOK (wid[4+1]!) (wid[4]!) (tid[4]!)=true ∧
   sf 4 0=zeroId ∧ sf 4 17=idsC[4]! ∧ pf 4 0=oneId := by decide +kernel
end ERKPhysical
