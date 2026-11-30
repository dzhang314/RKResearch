module
public import ERKNativePrefixZeroExtension
public import ERK12WidthEighteenActualFibreReads
public import ERK12WidthEighteenOriginalPrefixBudget
public import RKCert.ReviewedNative.ClockStableFiberSupport

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At each original clock, the true E6 fills the selected
prefix coordinate room in that fibre. The images in different
fibres are not asserted to arise simultaneously from one E6 vector. -/
theorem actual_sharp_prefix_fibre_full
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cut : Fin 18) (x : ClockSite (nodes A)) :
    clockFiberColumns (nodes A) ((treeSpace A 6).map (physicalPrefixMask cut)) x=
      clockFiberColumns (nodes A) (LinearMap.range (physicalPrefixMask cut)) x := by
  let c := nodes A
  let E := treeSpace A 6
  let P := physicalPrefixMask (K:=K) cut
  let T := (Finset.Iio cut).filter (fun i=>c i=(x:K))
  have full := actual_sharp_fibre_E6_restriction_full strict ho f6 T
    (a:=1-(x:K)) (fun i mem=>by
      change (1:K)-c i=1-(x:K)
      rw [(Finset.mem_filter.mp mem).2])
  have inc : E.map P≤P.range := le_trans (Submodule.map_mono le_top) (Submodule.map_top _).le
  apply le_antisymm (Submodule.map_mono inc) ?_
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  let goal := restrictStageColumns (K:=K) T (P v)
  have seen : goal ∈ E.map (restrictStageColumns T) := by
    rw [full]
    exact Submodule.mem_top
  obtain ⟨w,grade,agree⟩ := seen
  refine ⟨P w,⟨w,grade,rfl⟩,?_⟩
  ext i
  change P w i.val=P v i.val
  by_cases earlier : i.val < cut
  · have label : c i.val=(x:K) := congrArg Subtype.val i.property
    have there : i.val∈T := Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr earlier,label⟩
    have eq := congrFun agree ⟨i.val,there⟩
    change w i.val=P v i.val at eq
    change physicalPrefixMask cut w i.val=P v i.val
    rw [physicalPrefixMask_apply,ite_eq_left earlier]
    exact eq
  · simp [P,physicalPrefixMask_apply,earlier]

/-- The sum of actual prefix local noncore ranks is exactly the
number of original prefix slots minus the true restricted core rank.
This is a sum of separate true fibre read ranks, not global E6 rank. -/
theorem actual_sharp_prefix_local_noncore_exact
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cut : Fin 18) :
    let c := nodes A
    let E := (treeSpace A 6).map (physicalPrefixMask cut)
    let U := (sharpRawAnchoredBalanced A b).map (physicalPrefixMask cut)
    (∑ x : ClockSite c, (finrank K (clockFiberColumns c E x)-
        finrank K (clockFiberColumns c U x))) =
      cut.val-finrank K ((sharpRawAnchoredBalanced A b).map (restrictStageColumns (Finset.Iio cut))) := by
  dsimp only
  let c := nodes A
  let E := (treeSpace A 6).map (physicalPrefixMask cut)
  let G := sharpRawAnchoredBalanced A b
  let U := G.map (physicalPrefixMask cut)
  let V := (physicalPrefixMask (K:=K) cut).range
  have eSum : (∑ x : ClockSite c,finrank K (clockFiberColumns c E x))=cut.val := by
    have each (x : ClockSite c) : clockFiberColumns c E x=clockFiberColumns c V x :=
      actual_sharp_prefix_fibre_full strict ho f6 cut x
    have sumEq : (∑ x : ClockSite c,finrank K (clockFiberColumns c E x))=
        ∑ x : ClockSite c,finrank K (clockFiberColumns c V x) :=
      Finset.sum_congr rfl (fun x _=>by rw [each x])
    rw [sumEq]
    have stable : V.map (diag c)≤V := by
      have observed := physicalPrefixMask_preserves_clock_stable
        (K:=K) cut (c:=c) (U:=⊤) le_top
      rw [Submodule.map_top] at observed
      exact observed
    rw [sum_finrank_clockFiberColumns_eq_of_stable c V stable]
    exact physicalPrefixMask_full_rank cut
  have gSum : (∑ x : ClockSite c,finrank K (clockFiberColumns c U x))=
      finrank K (G.map (restrictStageColumns (Finset.Iio cut))) := by
    have stable : U.map (diag c)≤U :=
      physicalPrefixMask_preserves_clock_stable cut sharp_raw_anchored_balanced_clock_invariant
    rw [sum_finrank_clockFiberColumns_eq_of_stable c U stable]
    exact physicalPrefixMask_finrank cut G
  have inc : U≤E := Submodule.map_mono
    ((actual_sharp_raw_core_inside_quintic strict ho f6).trans
      ((zeroSpace_le_treeSpace A 5).trans (treeSpace_mono A (by decide))))
  have dim (x : ClockSite c) : finrank K (clockFiberColumns c U x)≤
      finrank K (clockFiberColumns c E x) :=
    Submodule.finrank_mono (Submodule.map_mono inc)
  change (∑ x : ClockSite c, (finrank K (clockFiberColumns c E x)-
    finrank K (clockFiberColumns c U x)))=_
  rw [Finset.sum_tsub_distrib _ (fun x _=>dim x),eSum,gSum]

#print axioms actual_sharp_prefix_fibre_full
#print axioms actual_sharp_prefix_local_noncore_exact

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
