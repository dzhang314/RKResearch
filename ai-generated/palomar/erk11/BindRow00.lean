module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_0 : (List.finRange 17).all (fun j=>addOK (sf 0 (j.val+1)) (sf 0 j.val) (af 0 j.val))=true ∧
   (idsB[0]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 0 (j.val+1)) (pf 0 j.val) (idsC[0]!))=true) ∧
   mulOK (tid[0]!) (idsB[0]!) (pf 0 11)=true ∧ addOK (wid[0+1]!) (wid[0]!) (tid[0]!)=true ∧
   sf 0 0=zeroId ∧ sf 0 17=idsC[0]! ∧ pf 0 0=oneId := by decide +kernel
end ERKPhysical
