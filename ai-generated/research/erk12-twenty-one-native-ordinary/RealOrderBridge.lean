module

public import PayReal
public import NextBush

/-! Conditional only on the finite stock arithmetic receipt inventory. -/

@[expose] public section
namespace ERK12Native.Physical
open RKResearch ERK12Native.Root ERK12Native.Attach ERK12Native.SourceBudget

theorem ordinary_twelve_from_receipts {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v)
    (rec : Word→List Recipe)
    (recOK : ∀ w, w.length≤5 → weightedStep memo supports w (rec w)=true)
    (pay : Word→Payments)
    (payOK : ∀ w, w.length≤5 → checkPay memo forms w (pay w)=true) :
    HasOrder 12 (A v s) (b v s) :=
  (RawFold.order_iff v s 12).mp
    (raw_order_from_payments (rootAt_real hv hs)
      (actual_payments (rootAt_real hv hs) rec recOK pay payOK))
end ERK12Native.Physical
#print axioms ERK12Native.Physical.ordinary_twelve_from_receipts
