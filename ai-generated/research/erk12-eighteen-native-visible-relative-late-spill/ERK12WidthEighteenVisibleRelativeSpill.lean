module
public import ERK12WidthEighteenPromoteLateSpill

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A genuine visible sharp quintic chart has a literal retained
cut with no earlier erasure and a late true sextic outside the
original clock spread. Minimal retained width forces either the
actual relative spill already, or a saturated tail whose exact
balanced spill pays both pools and is therefore outside. -/
theorem actual_sharp_visible_genuine_relative_late_spill
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠ ⊥) :
    ∃ Q : SharpPaidRetraction A b, Q.TailDeletionsOnly ∧
      ∃ cut : Fin 18, SharpRetainedCut Q.kept cut ∧ (∀ i : Fin 18,i < cut → i ∈ Q.kept) ∧
        ActualSharpLateSpreadSpill A b cut := by
  classical
  have start : ∃ n:ℕ,∃ Q : SharpPaidRetraction A b,Q.TailDeletionsOnly ∧ Q.kept.card=n := by
    let I : SharpPaidRetraction A b := PhysicalPaidRetraction.identity _ _ _ _
    exact ⟨I.kept.card,I,PhysicalPaidRetraction.identity_tailDeletionsOnly,rfl⟩
  obtain ⟨Q,tidy,minimal⟩ := Nat.find_spec start
  obtain ⟨r,cut⟩ := actual_sharp_retained_cut_exists strict ho f6 Q
  have six : (retainedAtOrAfter Q.kept r).card=6 := by
    rw [retainedAtOrAfter_card cut.kept,cut.five]
  refine ⟨Q,tidy,r,cut,fun i hi=>Q.no_earlier_original_removal tidy six hi,?_⟩
  by_cases realized : ActualSharpLateSpreadSpill A b r
  · exact realized
  · apply actual_sharp_promote_retained_late_spill strict ho f6 Q cut
    apply actual_sharp_saturated_tail_forces_late_spill strict ho f6 Q
    let S := sharpRetainedRawTail Q r
    have fromCut : S⊆retainedAtOrAfter Q.kept r := Finset.filter_subset _ _
    have inc : S⊆Q.kept := fun _ hi=>(mem_retainedAtOrAfter.mp (fromCut hi)).1
    have raw : ∀ i ∈ S,b i=0 := fun _ hi=>(mem_sharpRetainedRawTail.mp hi).2.2
    have stable (v : Fin 18→K) (_ : ∀ i ∉ Q.kept,v i=0)
        (kill : sharpRetainedTailProject Q r v=0) :
        sharpRetainedTailProject Q r (Q.project (mat A v))=0 :=
      actual_sharp_visible_fold_of_no_relative_spill strict ho f6 live Q cut realized kill
    have bot : (sharpRetainedTailProject Q r).ker=⊥ := by
      by_contra nontrivial
      let J := Q.fold S inc raw stable
      have smaller : J.kept.card < Q.kept.card :=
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

/-- One actual late pure outside the spread supplies the exact
grade-six pure line, measured on the original coordinates. -/
theorem actual_sharp_relative_spill_line
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18} (spill : ActualSharpLateSpreadSpill A b cut) :
    ∃ (η : Fin 18 → K),LateAt cut.val η ∧ η ∉ sharpForwardClockSpread A ∧
      zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η := by
  obtain ⟨η,pure,late,off⟩ := spill
  have dim := (actual_sharp_spill_spread_frame strict ho f6).1
  have inc : sharpForwardClockSpread A ⊔ K∙η ≤ zeroSpace A 6 :=
    sup_le (sharpForwardClockSpread_le A) ((Submodule.span_singleton_le_iff_mem _ _).mpr pure)
  have exactLine := Submodule.eq_of_le_of_finrank_le inc (by
    rw [Submodule.finrank_sup_span_singleton off,dim]
    exact f6.le)
  exact ⟨η,late,off,exactLine.symm⟩

#print axioms actual_sharp_visible_genuine_relative_late_spill
#print axioms actual_sharp_relative_spill_line

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
