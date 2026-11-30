module

public import RealOrderBridge
public import ContextData

/-! Native order of the unchanged algebraic Fin21 explicit tableau. -/

@[expose] public section
namespace ERK12Native.Physical
open RKResearch ERK12Native.Root ERK12Native.Attach

theorem ordinary_twelve {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v) :
    HasOrder 12 (A v s) (b v s) :=
  ordinary_twelve_from_receipts hv hs ctxRec ctxRec_ok ctxPay ctxPay_ok

theorem exists_literal_exact_twelve :
    ∃ v s : ℝ, (∀ i j,i≤j → A v s i j=0) ∧
      HasOrder 12 (A v s) (b v s) ∧ ¬HasOrder 13 (A v s) (b v s) := by
  obtain ⟨v,s,t,hv,hp,_,_,_,_,hs,_,_,_,_⟩:=exists_oriented
  exact ⟨v,s,strict v s,ordinary_twelve hp hs,not_order_thirteen hv hp hs⟩

end ERK12Native.Physical
#print axioms ERK12Native.Physical.ordinary_twelve
#print axioms ERK12Native.Physical.exists_literal_exact_twelve
#check ERK12Native.Physical.exists_literal_exact_twelve
