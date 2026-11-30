module
public import ERK12WidthEighteenCoreFreeCompletionPayment
public import RKCert.ReviewedNative.ClockBlockDetection

@[expose] public section
namespace RKCert.Endpoint

open scoped Classical
variable {K : Type*} [Field K] {s : ℕ}

/-- Arbitrary linear read data, not just one polynomial times a
fixed column, can be combined through truly disjoint clock masks. -/
theorem combine_all_physical_block_matches {c v : Fin s → K} {U : Submodule K (Fin s → K)}
    (mask : MaskInvariant c U) (n : ℕ) (blocks : ∀ a,blockMatch c v U a n) :
    ∃ u∈U,∀ i : Fin s,i.val<n → u i=v i := by
  choose w hw trace using blocks
  exact ⟨assembleBlocks c w,assembleBlocks_mem c mask w hw,fun i hi=>by
    rw [assembleBlocks_apply,trace (c i) i hi rfl]⟩

#print axioms combine_all_physical_block_matches

end RKCert.Endpoint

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
theorem actual_all_raw_mixed_prefix_mask_payment
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {inputStop outputStop : Fin 18} (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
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
  apply actual_all_raw_prefix_primitive_shadow_of_quintic_one_extra strict ho f6 allRaw step
    late line head f fd ((zeroSpace A 5).sub_mem inOld inHead)
  intro i hi
  have e := rep i hi
  rw [Pi.add_apply,evalNodes_apply] at e
  rw [Pi.sub_apply,e,add_sub_cancel_right]

#print axioms actual_all_raw_mixed_prefix_mask_payment

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
