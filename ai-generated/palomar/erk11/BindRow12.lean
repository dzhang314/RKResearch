module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_12 : (List.finRange 17).all (fun j=>addOK (sf 12 (j.val+1)) (sf 12 j.val) (af 12 j.val))=true ∧
   (idsB[12]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 12 (j.val+1)) (pf 12 j.val) (idsC[12]!))=true) ∧
   mulOK (tid[12]!) (idsB[12]!) (pf 12 11)=true ∧ addOK (wid[12+1]!) (wid[12]!) (tid[12]!)=true ∧
   sf 12 0=zeroId ∧ sf 12 17=idsC[12]! ∧ pf 12 0=oneId := by decide +kernel
end ERKPhysical
