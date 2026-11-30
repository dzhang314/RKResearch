module
public import ERK12WidthEighteenPrefixRefund

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Natural-number budget on the true original prefix. Paying the
known origin slot and the actual core restriction still leaves 6+r
slots in the clock-head forward comparison. This is not a claim of
global numerical row independence on that prefix. -/
theorem sharp_original_prefix_noncore_budget
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Q.kept) {r : ℕ}
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5) :
    (6+r)+finrank K ((sharpRawAnchoredBalanced A b).map
      (restrictStageColumns (Finset.Iio cut))) ≤ cut.val-1 := by
  have refund := sharp_omission_refund_prefix_rank Q C.nonOrigin keepEarly
  have exactCount := sharp_omissions_add_original_prefix Q C keepEarly
  omega

#print axioms sharp_original_prefix_noncore_budget

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
