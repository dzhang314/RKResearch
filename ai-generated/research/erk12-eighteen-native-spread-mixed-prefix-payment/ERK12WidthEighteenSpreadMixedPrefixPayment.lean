module
public import ERK12WidthEighteenMixedPrefixMaskPayment
public import ERK12WidthEighteenSpreadPaidPrimitive

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Paid exactly one extra original row for a mixed scalar-head
input whose previous local block conditions have been checked.
The actual U corrective column is assembled and the moving
portion lies in the genuine original F5 chain. -/
theorem actual_spread_mixed_prefix_mask_payment
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {inputStop outputStop : Fin 18} (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (f p : K[X]) (fd : f.natDegree≤5) (pd : p.degree < (r:WithBot ℕ))
    (blocks : ∀ a,blockMatch (nodes A) (evalNodes A f+weightedEval (nodes A) w p)
      (sharpRawAnchoredBalanced A b) a inputStop.val) :
    ∃ v∈sharpRawAnchoredBalanced A b,∃ P : K[X],P.degree<((r+1:ℕ):WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop →
        (primitive f).eval (nodes A i)=v i+P.eval (nodes A i)*w i := by
  have mask : MaskInvariant (nodes A) (sharpRawAnchoredBalanced A b) :=
    clock_mask_invariant (fun _ hv=>sharp_raw_anchored_balanced_clock_invariant
      (Submodule.mem_map_of_mem hv))
  obtain ⟨u,uG,rep⟩ := combine_all_physical_block_matches mask inputStop.val blocks
  have inOld := actual_sharp_raw_core_inside_quintic strict ho f6 uG
  have inHead := actual_quintic_head_polynomial_mem pure p pd
  apply actual_spread_prefix_primitive_shadow_of_quintic_one_extra strict step
    late line head f fd ((zeroSpace A 5).sub_mem inOld inHead)
  intro i hi
  have e := rep i hi
  rw [Pi.add_apply,evalNodes_apply] at e
  rw [Pi.sub_apply,e,add_sub_cancel_right]

#print axioms actual_spread_mixed_prefix_mask_payment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
