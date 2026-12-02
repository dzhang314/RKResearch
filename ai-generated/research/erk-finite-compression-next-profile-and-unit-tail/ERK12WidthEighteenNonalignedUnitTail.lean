module

public import ERK12WidthEighteenMinimumNonalignedTight
public import RKCert.ReviewedNative.TerminalCapacity

@[expose] public section

/-! # An actual unit last clock protects the tail without global alignment -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch Module
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- A local unit clock is sufficient for every reflected residual to
be zero at and beyond the actual last active original coordinate. -/
theorem LastActive.seed_tail_of_unit {t : Fin s} (last : LastActive b t)
    (strict : ∀ i j, i ≤ j → A i j = 0) (unit : nodes A t = 1) (k : ℕ) :
    reflectedStageRow A b k ∈ tailZero t := by
  apply mem_tailZero.mpr
  intro i ti
  have w : ∀ j, t < j → reflectedStageWeight A b k j = 0 := by
    intro j tj
    simp [reflectedStageWeight,last.after j tj]
  have m : (A.transpose *ᵥ reflectedStageWeight A b k) i = 0 :=
    transpose_tail_zero strict w ti
  have e : reflectedStageWeight A b (k+1) i = 0 := by
    by_cases eq : i = t
    · subst i
      have y : reflectedClock A t = 0 := by simp [reflectedClock,unit]
      simp [reflectedStageWeight,y,pow_succ]
    · simp [reflectedStageWeight,last.after i (lt_of_le_of_ne ti (Ne.symm eq))]
  simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,m,e,smul_zero,sub_zero]

/-- The initial seed need not vanish globally; no true reverse flag
reaches the protected local unit last-active tail. -/
theorem LastActive.back_tail_of_unit {t : Fin s} (last : LastActive b t)
    (strict : ∀ i j, i ≤ j → A i j = 0) (unit : nodes A t = 1) (n : ℕ) :
    back A b n ≤ tailZero t := by
  induction n with
  | zero =>
    change K ∙ firstSeed A b ≤ _
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (last.seed_tail_of_unit strict unit 0)
  | succ n ih =>
    change _ ⊔ _ ⊔ _ ⊔ _ ≤ _
    refine sup_le (sup_le (sup_le ih ?_) ?_) ?_
    · rintro _ ⟨v,hv,rfl⟩
      apply mem_tailZero.mpr
      intro i ti
      exact transpose_tail_zero strict (fun _ h => mem_tailZero.mp (ih hv) _ h.le) ti
    · rintro _ ⟨v,hv,rfl⟩
      apply mem_tailZero.mpr
      intro i ti
      rw [diag_apply,mem_tailZero.mp (ih hv) i ti,mul_zero]
    · exact (Submodule.span_singleton_le_iff_mem ..).mpr
        (last.seed_tail_of_unit strict unit 1)

end
end RKResearch.Certified.Graded.Reverse

namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At nonaligned minimum rank, a genuine unit last-active stage has
its literal physical coordinate in the original numerical E6. The
unit clock is a hypothesis, not inferred from nonalignment. -/
theorem actual_minimum_nonaligned_unit_axis
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0)
    {t : Fin 18} (last : LastActive b t) (unit : nodes A t = 1) :
    ∀ i, t ≤ i → coordinate (K:=K) i ∈ treeSpace A 6 := by
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  intro i ti
  apply coordinate_mem_of_annih_zero (treeSpace A 6) i
  intro v hv
  rw [←T.measured.backFull] at hv
  exact mem_tailZero.mp (last.back_tail_of_unit strict unit 4 hv) i ti

#print axioms Reverse.LastActive.seed_tail_of_unit
#print axioms Reverse.LastActive.back_tail_of_unit
#print axioms actual_minimum_nonaligned_unit_axis
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
