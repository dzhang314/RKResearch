module
public import ERK12WidthEighteenSpreadQZeroMixedOpening
public import ERK12WidthEighteenSpreadPaidPrimitive
public import ERK12WidthEighteenSpreadLocalReadIndependence
public import ERK12WidthEighteenFreeModelKeepsTies
public import ERK12WidthEighteenModelOpeningTies

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A model with an observed scalar has retained its genuine
nonzero opening tie at this actual prefix whenever any model
cardinal is still free. The proof forbids a genuine second
local read before all open, not just its chosen chronology. -/
theorem actual_spread_qzero_seen_model_tie_while_another_free
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut stop : Fin 18} (le : stop ≤ cut)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {γ x : K} (γr : originalLobattoClockD γ=0) (xr : originalLobattoClockD x=0)
    (free : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ stop.val)
    (seen : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x stop.val) :
    ∃ z : K,z ≠ 0 ∧ blockMatch (nodes A) (1-z • w) (sharpRawAnchoredBalanced A b) x stop.val ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) x stop.val := by
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  obtain ⟨n,early,was,new⟩ := exists_first_failed_actual_read seen
  let ix : Fin 18 := ⟨n,early.trans stop.isLt⟩
  have ixC : ix<cut := (show ix<stop from early).trans_le le
  obtain ⟨cl,_,active,z,z0,tie⟩ := actual_spread_qzero_first_model_constant_is_mixed strict ho f6
    ixC late line head core Qzero xr was new
  have nLe : n+1 ≤ stop.val := Nat.succ_le_of_lt early
  refine ⟨z,z0,?_,fun h=>active (blockMatch_of_earlier_prefix nLe h)⟩
  by_contra failure
  let S := clockLabel c ix
  have sx : (S:K)=x := cl
  have cap := actual_spread_qzero_free_cardinal_forbids_model_completion strict ho f6 le le
    (Nat.le_succ _) late line head core Qzero γr free S (by rw [sx]; exact xr)
  have indep : 2 ≤ sharpLocalNoncoreDebit A b stop S := by
    apply (actual_spread_local_completion_iff strict ho f6 stop (late.mono le)
      line head S).mpr
    intro p q pay
    rw [sx] at pay
    exact first_tie_failure_forces_independent_read nLe tie active failure p q pay
  change sharpLocalNoncoreDebit A b stop S ≤ 1 at cap
  omega

/-- If the constant is still free now but genuinely observed
later in the measured bank, the head card is also free now:
neither feature could become observable before its mixed opening. -/
theorem actual_spread_qzero_future_model_opening_keeps_its_head_free
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut stop : Fin 18} (le : stop ≤ cut)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {γ : K} (γr : originalLobattoClockD γ=0)
    (free : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ stop.val)
    (eventual : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ cut.val) :
    blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ stop.val := by
  obtain ⟨n,early,was,new⟩ := exists_first_failed_actual_read eventual
  let ix : Fin 18 := ⟨n,early.trans cut.isLt⟩
  have ixC : ix<cut := early
  have nLe : stop.val ≤ n := by
    by_contra off
    exact new (blockMatch_of_earlier_prefix (show n+1 ≤ stop.val by omega) free)
  obtain ⟨_,old,_,_⟩ := actual_spread_qzero_first_model_constant_is_mixed strict ho f6 ixC late
    line head core Qzero γr was new
  exact blockMatch_of_earlier_prefix nLe old

#print axioms actual_spread_qzero_seen_model_tie_while_another_free
#print axioms actual_spread_qzero_future_model_opening_keeps_its_head_free
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
