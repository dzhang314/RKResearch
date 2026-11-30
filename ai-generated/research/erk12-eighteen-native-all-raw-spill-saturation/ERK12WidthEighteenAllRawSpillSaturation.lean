module
public import ERK12WidthEighteenAllRawFold

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Start from the genuine original tableau, fold only the local raw
kernels whose paid advances have no living part, and stop at an
actual late pure spill or a true raw-saturated retained suffix.
No all-distinct/no-spill premise is used, and no original row before
the finally measured cut can have been removed. -/
theorem actual_sharp_all_raw_saturated_or_actual_late_spill
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    ∃ Q : SharpPaidRetraction A b, Q.TailDeletionsOnly ∧
      ∃ cut : Fin 18, SharpRetainedCut Q.kept cut ∧ (∀ i : Fin 18,i<cut → i∈Q.kept) ∧
        (SaturatedRawTail Q cut ∨ ActualSharpLateSpill A b cut) := by
  classical
  have start : ∃ n:ℕ,∃ Q : SharpPaidRetraction A b,Q.TailDeletionsOnly ∧ Q.kept.card=n := by
    let I : SharpPaidRetraction A b := PhysicalPaidRetraction.identity _ _ _ _
    exact ⟨I.kept.card,I,PhysicalPaidRetraction.identity_tailDeletionsOnly,rfl⟩
  obtain ⟨Q,tidy,minimal⟩ := Nat.find_spec start
  obtain ⟨r,cut⟩ := actual_sharp_retained_cut_exists strict ho f6 Q
  have six : (retainedAtOrAfter Q.kept r).card=6 := by
    rw [retainedAtOrAfter_card cut.kept,cut.five]
  refine ⟨Q,tidy,r,cut,fun i hi=>Q.no_earlier_original_removal tidy six hi,?_⟩
  by_cases realized : ActualSharpLateSpill A b r
  · exact Or.inr realized
  · apply Or.inl
    let S := sharpRetainedRawTail Q r
    have fromCut : S⊆retainedAtOrAfter Q.kept r := Finset.filter_subset _ _
    have inc : S⊆Q.kept := fun _ hi=>(mem_retainedAtOrAfter.mp (fromCut hi)).1
    have raw : ∀ i∈S,b i=0 := fun _ hi=>(mem_sharpRetainedRawTail.mp hi).2.2
    have stable (v : Fin 18→K) (_ : ∀ i∉Q.kept,v i=0)
        (kill : sharpRetainedTailProject Q r v=0) :
        sharpRetainedTailProject Q r (Q.project (mat A v))=0 :=
      actual_sharp_all_raw_fold_of_no_late_spill strict ho f6 allRaw Q cut realized kill
    have bot : (sharpRetainedTailProject Q r).ker=⊥ := by
      by_contra nontrivial
      let J := Q.fold S inc raw stable
      have smaller : J.kept.card<Q.kept.card :=
        Q.next_kept_decreases inc nontrivial
      have eligible : J.TailDeletionsOnly :=
        Q.tailDeletionsOnly_fold tidy six.le S fromCut raw stable
      have least := Nat.find_min' start
        (show ∃ V : SharpPaidRetraction A b,V.TailDeletionsOnly ∧ V.kept.card=J.kept.card from
          ⟨J,eligible,rfl⟩)
      omega
    refine ⟨cut,?_,?_⟩
    · intro i iS
      have keep := selected_is_latest_of_trivial_projection_kernel bot iS
      exact (mem_localActiveFibre.mp (latestClockRep_member keep)).2.2
    · intro i iS j jS eq
      have ki := selected_is_latest_of_trivial_projection_kernel bot iS
      have kj := selected_is_latest_of_trivial_projection_kernel bot jS
      rw [eq,kj] at ki
      exact (Option.some.inj ki).symm

#print axioms actual_sharp_all_raw_saturated_or_actual_late_spill

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
