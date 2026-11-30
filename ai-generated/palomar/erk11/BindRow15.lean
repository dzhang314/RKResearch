module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_15 : (List.finRange 17).all (fun j=>addOK (sf 15 (j.val+1)) (sf 15 j.val) (af 15 j.val))=true ∧
   (idsB[15]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 15 (j.val+1)) (pf 15 j.val) (idsC[15]!))=true) ∧
   mulOK (tid[15]!) (idsB[15]!) (pf 15 11)=true ∧ addOK (wid[15+1]!) (wid[15]!) (tid[15]!)=true ∧
   sf 15 0=zeroId ∧ sf 15 17=idsC[15]! ∧ pf 15 0=oneId := by decide +kernel
end ERKPhysical
