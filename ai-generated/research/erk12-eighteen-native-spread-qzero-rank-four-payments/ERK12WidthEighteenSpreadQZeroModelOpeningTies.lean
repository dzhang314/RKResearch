module
public import ERK12WidthEighteenSpreadQZeroMixedOpening
public import ERK12WidthEighteenSpreadLocalReadIndependence
public import ERK12WidthEighteenModelOpeningTies
public import ERK12WidthEighteenSpreadQZeroFirstModelCompletion

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Keep the same nonzero opening ratio across the genuine first
completion at all other model fibres. No numerical read is refit. -/
theorem actual_spread_qzero_model_opening_ties_at_first_completion
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18} {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (root : ∀ a∈M,originalLobattoClockD a=0)
    (T : SharpFirstModelCompletion A b cut M) :
    ∀ a∈M,∃ z : K,z≠0 ∧
      (¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a T.inputStop.val) ∧
      blockMatch (nodes A) (1-z • w) (sharpRawAnchoredBalanced A b) a T.inputStop.val ∧
      (a≠(T.completion:K) →
        blockMatch (nodes A) (1-z • w) (sharpRawAnchoredBalanced A b) a T.outputStop.val) := by
  intro a am
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  have iLEo : T.inputStop≤T.outputStop := by
    change T.inputStop.val≤T.outputStop.val
    rw [T.successor]
    exact Nat.le_succ _
  have iLEc := iLEo.trans T.measured
  obtain ⟨n,nL,earlier,new⟩ := exists_first_failed_actual_read (T.observed a am)
  let ix : Fin 18 := ⟨n,nL.trans T.inputStop.isLt⟩
  have ic : ix<cut := (show ix<T.inputStop from nL).trans_le iLEc
  obtain ⟨cl,_,active,z,z0,tie⟩ := actual_spread_qzero_first_model_constant_is_mixed strict ho f6
    ic late line head core Qzero (root a am) earlier new
  let x := clockLabel c ix
  have xa : (x:K)=a := cl
  have na : n+1≤T.inputStop.val := Nat.succ_le_of_lt nL
  have headOld : ¬blockMatch c w G a T.inputStop.val :=
    fun old=>active (blockMatch_of_earlier_prefix na old)
  have keepInput : blockMatch c (1-z • w) G a T.inputStop.val := by
    by_contra fail
    apply T.beforeIncomplete x (by rw [xa]; exact am)
    apply (actual_spread_local_completion_iff strict ho f6 T.inputStop
      (late.mono iLEc) line head x).mpr
    intro p q hp
    rw [xa] at hp
    exact first_tie_failure_forces_independent_read na tie active fail p q hp
  refine ⟨z,z0,headOld,keepInput,fun off=>?_⟩
  by_contra fail
  have xn : x≠T.completion := by
    intro eq
    apply off
    exact xa.symm.trans (congrArg Subtype.val eq)
  apply T.otherIncomplete x (by rw [xa]; exact am) xn
  apply (actual_spread_local_completion_iff strict ho f6 T.outputStop
    (late.mono T.measured) line head x).mpr
  intro p q hp
  rw [xa] at hp
  exact first_tie_failure_forces_independent_read (show T.inputStop.val≤T.outputStop.val from iLEo)
    keepInput headOld fail p q hp

#print axioms actual_spread_qzero_model_opening_ties_at_first_completion
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
