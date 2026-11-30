module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_6 : (List.finRange 17).all (fun j=>addOK (sf 6 (j.val+1)) (sf 6 j.val) (af 6 j.val))=true ∧
   (idsB[6]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 6 (j.val+1)) (pf 6 j.val) (idsC[6]!))=true) ∧
   mulOK (tid[6]!) (idsB[6]!) (pf 6 11)=true ∧ addOK (wid[6+1]!) (wid[6]!) (tid[6]!)=true ∧
   sf 6 0=zeroId ∧ sf 6 17=idsC[6]! ∧ pf 6 0=oneId := by decide +kernel
end ERKPhysical
