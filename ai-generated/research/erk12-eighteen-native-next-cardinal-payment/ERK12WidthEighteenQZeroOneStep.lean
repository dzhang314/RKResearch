module
public import ERK12WidthEighteenActualNextPrimitive
public import ERK12WidthEighteenQZeroConstantMatching

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- One extra physical prefix row is paid by the actual strict
advance of a still-clearable model cardinal. The later original
stage must still be before the authentic measured cut. -/
theorem actual_qzero_free_cardinal_next_step
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut inputStop outputStop : Fin 18} (inputLE : inputStop ≤ cut) (outputLE : outputStop ≤ cut)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α γ : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (root : originalLobattoClockD γ=0)
    (free : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ inputStop.val) :
    ∃ v∈sharpRawAnchoredBalanced A b,∃ P : K[X],P.degree<((r+1:ℕ):WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop →
        (primitive (cardinalInput γ)).eval (nodes A i)=v i+P.eval (nodes A i)*w i := by
  obtain ⟨u,inG,read⟩ :=
    actual_qzero_missing_model_cardinal_clear core (late.mono inputLE) Qzero root free
  exact actual_all_raw_prefix_primitive_shadow_one_extra strict ho f6 allRaw step
    (late.mono outputLE) line head (cardinalInput γ) (cardinal_input_degree γ) inG read

#print axioms actual_qzero_free_cardinal_next_step

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
