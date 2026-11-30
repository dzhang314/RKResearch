module
public import ERK12WidthEighteenSharpLatestProjection
public import ERK12LatestPaidProjection

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev sharpLatestAdvance (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :=
  latestReducedAdvance (sharpRawLateMask b) (reflectedClock A) (quadraticSeed A b) A

theorem sharpLatestAdvance_strict (ha : ∀ i j,i≤j→A i j=0) :
    Causal (Equiv.refl _) (sharpLatestAdvance A b) :=
  latestReducedAdvance_causal _ _ _ ha

theorem sharpLatestProjection_preserves_h_mark (v : Fin 18→K) (k : ℕ) :
    row (reflectedHMark A b k) (sharpLatestProjection A b v)=row (reflectedHMark A b k) v := by
  rw [sharp_h_mark_eq_clockMoment,sharp_h_mark_eq_clockMoment]
  exact latestClockProjection_preserves_h_moments _ _ _ _ _

variable [CharZero K]

/-- Each paid linear word descends on the actual projection. When
v is the old constant column the right argument is its transport,
not a newly supplied constant on a new ordinary tableau. -/
theorem actual_sharp_latest_paid_word
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (conditions : NoLivingSpill A b ∨ LiveClockInjective A b)
    (word : List Bool) (v : Fin 18→K) :
    sharpLatestProjection A b (paidStageWord (mat A) (diag (reflectedClock A)) word v)=
      paidStageWord (sharpLatestAdvance A b) (diag (reflectedClock A)) word
        (sharpLatestProjection A b v) :=
  latestPaidStageWord_intertwines _ _ _ _ (actual_sharp_latest_projection_stable ha ho f6 conditions)
    word v

/-- On the actual projection image, the exact original h-band
criterion also characterizes the projected grade six. A vector
outside that image is not claimed to belong to the paid quotient. -/
theorem actual_sharp_latest_projected_E6_iff_marks
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18→K} (image : v∈(sharpLatestProjection A b).range) :
    v∈(treeSpace A 6).map (sharpLatestProjection A b) ↔
      ∀ k : Fin 4,row (reflectedHMark A b k.val) v=0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩ k
    rw [sharpLatestProjection_preserves_h_mark]
    exact (actual_sharp_E6_iff_h_marks ha ho f6 w).mp hw k
  · intro marks
    obtain ⟨w,rfl⟩ := image
    apply Submodule.mem_map_of_mem
    apply (actual_sharp_E6_iff_h_marks ha ho f6 w).mpr
    intro k
    rw [←sharpLatestProjection_preserves_h_mark]
    exact marks k

#print axioms sharpLatestAdvance_strict
#print axioms actual_sharp_latest_paid_word
#print axioms actual_sharp_latest_projected_E6_iff_marks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
