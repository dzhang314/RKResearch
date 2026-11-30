module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_16 : (List.finRange 17).all (fun j=>addOK (sf 16 (j.val+1)) (sf 16 j.val) (af 16 j.val))=true ∧
   (idsB[16]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 16 (j.val+1)) (pf 16 j.val) (idsC[16]!))=true) ∧
   mulOK (tid[16]!) (idsB[16]!) (pf 16 11)=true ∧ addOK (wid[16+1]!) (wid[16]!) (tid[16]!)=true ∧
   sf 16 0=zeroId ∧ sf 16 17=idsC[16]! ∧ pf 16 0=oneId := by decide +kernel
end ERKPhysical
