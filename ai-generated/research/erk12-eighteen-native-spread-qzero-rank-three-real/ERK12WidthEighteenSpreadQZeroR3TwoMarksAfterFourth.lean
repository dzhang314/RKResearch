module
public import ERK12WidthEighteenQZeroR3TwoMarksAfterFourth
public import ERK12WidthEighteenSpreadQZeroR3SecondMarkPayment
public import ERK12NativeOneFreeLinearShiftExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The nonmodel second mark after the literal fourth opening
would preserve an affine one-free scalar room under the
actually paid shift. This is excluded by the two distinct
roots of the exact shifted Euler polynomial. -/
theorem actual_spread_qzero_rank_three_two_marks_after_fourth_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18}
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (five : M.card=5)
    (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    {T : SharpRankThreeLiteralFifth A b w cut M} (E : SharpRankThreeTwoMarksTiming T)
    (later : E.fourthOut ≤ E.markIn) : False := by
  exact fixed_one_free_linear_forward_shift_false M five (fun x hx=>(model x).mp hx)
    T.clockMem (sharpSecondMarkInputWeight E) (sharp_second_mark_weight_free_zero E)
    (fun _ hx off=>sharp_second_mark_weight_peer_nonzero E hx off)
    (actual_spread_qzero_rank_three_second_mark_linear_shift_payment strict ho f6 late line
      pure head core Qzero model E later)

#print axioms actual_spread_qzero_rank_three_two_marks_after_fourth_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
