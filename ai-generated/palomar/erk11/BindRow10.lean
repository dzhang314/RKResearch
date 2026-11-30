module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_10 : (List.finRange 17).all (fun j=>addOK (sf 10 (j.val+1)) (sf 10 j.val) (af 10 j.val))=true ∧
   (idsB[10]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 10 (j.val+1)) (pf 10 j.val) (idsC[10]!))=true) ∧
   mulOK (tid[10]!) (idsB[10]!) (pf 10 11)=true ∧ addOK (wid[10+1]!) (wid[10]!) (tid[10]!)=true ∧
   sf 10 0=zeroId ∧ sf 10 17=idsC[10]! ∧ pf 10 0=oneId := by decide +kernel
end ERKPhysical
