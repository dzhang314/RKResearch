module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_7 : (List.finRange 17).all (fun j=>addOK (sf 7 (j.val+1)) (sf 7 j.val) (af 7 j.val))=true ∧
   (idsB[7]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 7 (j.val+1)) (pf 7 j.val) (idsC[7]!))=true) ∧
   mulOK (tid[7]!) (idsB[7]!) (pf 7 11)=true ∧ addOK (wid[7+1]!) (wid[7]!) (tid[7]!)=true ∧
   sf 7 0=zeroId ∧ sf 7 17=idsC[7]! ∧ pf 7 0=oneId := by decide +kernel
end ERKPhysical
