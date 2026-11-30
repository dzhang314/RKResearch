module

public import BindData

@[expose] public section
namespace ERKPhysical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem row_13 : (List.finRange 17).all (fun j=>addOK (sf 13 (j.val+1)) (sf 13 j.val) (af 13 j.val))=true ∧
   (idsB[13]! = zeroId ∨ (List.finRange 11).all (fun j=>mulOK (pf 13 (j.val+1)) (pf 13 j.val) (idsC[13]!))=true) ∧
   mulOK (tid[13]!) (idsB[13]!) (pf 13 11)=true ∧ addOK (wid[13+1]!) (wid[13]!) (tid[13]!)=true ∧
   sf 13 0=zeroId ∧ sf 13 17=idsC[13]! ∧ pf 13 0=oneId := by decide +kernel
end ERKPhysical
