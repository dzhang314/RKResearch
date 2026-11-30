module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_2 : (List.finRange 17).all (fun j=>addOK (sf 2 (j.val+1)) (sf 2 j.val) (af 2 j.val))=true ∧
   (idsB[2]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 2 (j.val+1)) (pf 2 j.val) (idsC[2]!))=true) ∧
   mulOK (tid[2]!) (idsB[2]!) (pf 2 11)=true ∧ addOK (wid[2+1]!) (wid[2]!) (tid[2]!)=true ∧
   sf 2 0=zeroId ∧ sf 2 17=idsC[2]! ∧ pf 2 0=oneId := by decide +kernel
end ERKPhysical
