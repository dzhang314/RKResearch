module
public import ERK12WidthEighteenActualLocalReadIndependence
public import ERK12WidthEighteenQZeroMixedOpening
public import ERKNativeClockBlockLinearReads

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Data of the real physical step where the first model fibre
completes. The others remain incomplete at that same step;
every true model scalar read is already observable before it. -/
structure SharpFirstModelCompletion (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (cut : Fin 18) (M : Finset K) where
  inputStop : Fin 18
  outputStop : Fin 18
  measured : outputStop≤cut
  successor : outputStop.val=inputStop.val+1
  completion : ClockSite (nodes A)
  completionModel : (completion:K)∈M
  physicalClock : nodes A inputStop=(completion:K)
  observed : ∀ x∈M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x inputStop.val
  beforeIncomplete : ∀ x : ClockSite (nodes A),(x:K)∈M → ¬2≤sharpLocalNoncoreDebit A b inputStop x
  completes : 2≤sharpLocalNoncoreDebit A b outputStop completion
  otherIncomplete : ∀ x : ClockSite (nodes A),(x:K)∈M → x≠completion →
    ¬2≤sharpLocalNoncoreDebit A b outputStop x

private theorem grow_other_clock_match {n : ℕ} {s : Fin n} {c v : Fin n→K}
    {U : Submodule K (Fin n→K)} {a : K}
    (off : c s≠a) (matchOld : blockMatch c v U a s.val) :
    blockMatch c v U a (s.val+1) := by
  by_contra h
  exact off (clock_of_first_failed_actual_read s matchOld h)

variable [CharZero K]

/-- Select the actual first chronological model completion.
A still-free true cardinal would forbid its two independent
reads at this one-step payment, so each model opening is earlier. -/
theorem actual_qzero_select_first_model_completion
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (root : ∀ a∈M,originalLobattoClockD a=0)
    (existsComplete : ∃ x : ClockSite (nodes A),(x:K)∈M ∧ 2≤sharpLocalNoncoreDebit A b cut x) :
    Nonempty (SharpFirstModelCompletion A b cut M) := by
  let G := sharpRawAnchoredBalanced A b
  let c := nodes A
  let hit (i : ℕ) := ∃ n : Fin 18,n.val=i ∧ n≤cut ∧
    ∃ x : ClockSite c,(x:K)∈M ∧ 2≤sharpLocalNoncoreDebit A b n x
  have ex : ∃ i,hit i := ⟨cut.val,cut,rfl,le_rfl,existsComplete⟩
  obtain ⟨later,description,laterLE,q,mq,two⟩ := Nat.find_spec ex
  have positive : 0<later.val := by
    by_contra notPos
    have lz : later.val=0 := by omega
    have complete := (actual_all_raw_local_completion_iff strict ho f6 allRaw later
      (late.mono laterLE) line head q).mp two
    have impossible := complete 1 0 (by
      simp only [one_smul,zero_smul,add_zero,lz]
      exact blockMatch_at_empty_prefix c 1 G (q:K))
    exact one_ne_zero impossible.1
  let row : Fin 18 := ⟨later.val-1,(Nat.sub_le _ _).trans_lt later.isLt⟩
  have afterStep : later.val=row.val+1 := by dsimp [row]; omega
  have rowLELater : row≤later := Nat.sub_le _ _
  have rowLECut : row≤cut := rowLELater.trans laterLE
  have prior (x : ClockSite c) (xm : (x:K)∈M) : ¬2≤sharpLocalNoncoreDebit A b row x := by
    intro read
    have lt : row.val<Nat.find ex := by rw [←description,afterStep]; exact Nat.lt_succ_self _
    exact (Nat.find_min ex lt) ⟨row,rfl,rowLECut,x,xm,read⟩
  have changed (x : ClockSite c) (xm : (x:K)∈M)
      (fresh : 2≤sharpLocalNoncoreDebit A b later x) : c row=(x:K) := by
    by_contra off
    apply prior x xm
    apply (actual_all_raw_local_completion_iff strict ho f6 allRaw row
      (late.mono rowLECut) line head x).mpr
    intro p q m
    have e := grow_other_clock_match off m
    rw [←afterStep] at e
    exact (actual_all_raw_local_completion_iff strict ho f6 allRaw later
      (late.mono laterLE) line head x).mp fresh p q e
  have clock := changed q mq two
  have opens (x : K) (xm : x∈M) : ¬blockMatch c 1 G x row.val := by
    intro free
    have cap := actual_qzero_free_cardinal_forbids_model_completion strict ho f6 allRaw
      rowLECut laterLE afterStep.le late line head core Qzero (root x xm) free q (root _ mq)
    change sharpLocalNoncoreDebit A b later q≤1 at cap
    omega
  refine ⟨⟨row,later,laterLE,afterStep,q,mq,clock,opens,prior,two,?_⟩⟩
  intro x xm other twoX
  exact other (Subtype.ext ((changed x xm twoX).symm.trans clock))

#print axioms actual_qzero_select_first_model_completion
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
