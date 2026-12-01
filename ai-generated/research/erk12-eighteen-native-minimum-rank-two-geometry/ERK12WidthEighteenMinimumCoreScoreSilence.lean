module
public import ERK12WidthEighteenMinimumRankThreeScores

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- In the literal seven-score minimum chart, every original
clock-stable subspace of F4 is pointwise h-silent. The previous
paired-quartic theorem applies to the two actual paid reads v,Yv. -/
theorem actual_minimum_seven_scores_core_silent
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (S : Finset (Fin 18)) (seven : S.card=7) (inj : Set.InjOn (reflectedClock A) S)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a)
    {U : Submodule K (Fin 18→K)} (inside : U≤zeroSpace A 4)
    (stable : U.map (diag (nodes A))≤U) :
    ∀ u∈U,∀ i,quadraticSeed A b i*u i=0 := by
  intro v hv
  have cy : diag (reflectedClock A) v=v-diag (nodes A) v := by
    funext i
    simp only [diag_apply,Pi.sub_apply]
    change ((1:K)-nodes A i)*v i=_
    rw [sub_mul,one_mul]
  have yU : diag (reflectedClock A) v∈U := by
    rw [cy]
    exact U.sub_mem hv (stable (Submodule.mem_map_of_mem hv))
  exact actual_minimum_seven_score_quartic_pair_silent strict ho f6 D F S seven inj scores
    offUnit T four active v (inside hv) (inside yU)

#print axioms actual_minimum_seven_scores_core_silent

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
