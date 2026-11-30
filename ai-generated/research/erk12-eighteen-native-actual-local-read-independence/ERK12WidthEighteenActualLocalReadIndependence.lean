module
public import ERKNativeTwoReadIndependence
public import ERK12WidthEighteenQZeroRawOpening
public import ERK12WidthEighteenQZeroRankFourCompletionCount

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Each measured original local image is exactly its raw core,
constant and head. Only universal one-fibre E6 information is
used; no simultaneous nonlocal extension is involved. -/
theorem actual_all_raw_prefix_local_two_read_eq
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (x : ClockSite (nodes A)) :
    let L := sharpPrefixFibreRead A cut x
    let G := (sharpRawAnchoredBalanced A b).map L
    (treeSpace A 6).map L=(G ⊔ K ∙ L 1) ⊔ K ∙ L w := by
  dsimp only
  let L := sharpPrefixFibreRead A cut x
  let E := treeSpace A 6
  let G := sharpRawAnchoredBalanced A b
  have raw : G≤E := (actual_sharp_raw_core_inside_quintic strict ho f6).trans
    ((zeroSpace_le_treeSpace A 5).trans (treeSpace_mono A (by decide)))
  have one : (1 : Fin 18→K)∈E := by
    have h := evalNodes_mem_treeSpace A (1:K[X]) (q:=6) (by simp)
    have eq : evalNodes A (1:K[X])=1 := by
      funext i
      exact eval_one
    rw [eq] at h
    exact h
  have atW := actual_chain_head_mem (diag (nodes A)) G w r
  rw [←head,←actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw] at atW
  have act : w∈E := (zeroSpace_le_treeSpace A 6) (Submodule.mem_inf.mp atW).1
  refine le_antisymm (actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x)
    (sup_le (sup_le (Submodule.map_mono raw) ?_) ?_)
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_map_of_mem one)
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_map_of_mem act)

/-- Actual two-read completion is independent constant and head
in the original prefix quotient by the true restricted core. -/
theorem actual_all_raw_local_completion_iff
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (x : ClockSite (nodes A)) :
    2≤sharpLocalNoncoreDebit A b cut x ↔ ∀ α β : K,
      blockMatch (nodes A) (α • (1:Fin 18→K)+β • w)
        (sharpRawAnchoredBalanced A b) (x:K) cut.val → α=0 ∧ β=0 := by
  let L := sharpPrefixFibreRead A cut x
  let U := (sharpRawAnchoredBalanced A b).map L
  have span : (treeSpace A 6).map L=(U ⊔ K∙L 1) ⊔ K∙L w :=
    actual_all_raw_prefix_local_two_read_eq strict ho f6 allRaw cut late line head x
  change 2≤finrank K ((treeSpace A 6).map L)-finrank K U ↔ _
  rw [two_read_relative_rank_iff_coefficient_independence span]
  constructor
  · intro paid α β h
    apply paid α β
    have m := (sharp_blockMatch_iff_fibre_read cut x (sharpRawAnchoredBalanced A b)
      (α • (1:Fin 18→K)+β • w)).mp h
    change L (α • (1:Fin 18→K)+β • w)∈U at m
    rw [map_add,map_smul,map_smul] at m
    exact m
  · intro paid α β h
    apply paid α β
    apply (sharp_blockMatch_iff_fibre_read cut x (sharpRawAnchoredBalanced A b)
      (α • (1:Fin 18→K)+β • w)).mpr
    change L (α • (1:Fin 18→K)+β • w)∈U
    rw [map_add,map_smul,map_smul]
    exact h

#print axioms actual_all_raw_prefix_local_two_read_eq
#print axioms actual_all_raw_local_completion_iff
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
