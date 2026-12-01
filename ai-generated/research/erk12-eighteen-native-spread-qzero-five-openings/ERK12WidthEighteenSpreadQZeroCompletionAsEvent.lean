module
public import ERK12WidthEighteenSpreadLocalReadIndependence
public import ERK12WidthEighteenClockEventGeometry
public import ERK12WidthEighteenClockMarkState
public import ERKNativeClockBlockEventSet
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

variable [CharZero K]

/-- At an actually completed measured model fibre, the old
opening tie fails even if it is tested with coefficient zero. -/
theorem actual_spread_completed_model_is_sharp_event
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (n : Fin 18)
    {η : Fin 18→K} (late : LateAt n.val η) (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {M : Finset K} (z : K→K)
    (x : ClockSite (nodes A)) (xm : (x:K) ∈ M) (complete : 2 ≤ sharpLocalNoncoreDebit A b n x) :
    (x:K) ∈ sharpFixedOpeningEvents A b w M z n := by
  apply (mem_sharp_fixed_opening_event_model xm).mpr
  intro tie
  have indep := (actual_spread_local_completion_iff strict ho f6 n late line head x).mp complete
  apply (one_ne_zero : (1:K) ≠ 0)
  apply (indep 1 (-z (x:K)) ?_).1
  rwa [one_smul,neg_smul,←sub_eq_add_neg]

#print axioms actual_spread_completed_model_is_sharp_event

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
