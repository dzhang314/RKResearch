module
public import ERK12WidthEighteenMinimumRankThreeScores
public import ERK12WidthEighteenMinimumLostOriginRealCubic
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix Classical
noncomputable section

section Generic

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The seventh score is the literal raw origin, not a seventh
living Gaussian node. All labels remain those of A. -/
theorem actual_minimum_lost_origin_has_seven_scores
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (lost : b 0=0) :
    ∃ S : Finset (Fin 18), S.card=7 ∧ Set.InjOn (reflectedClock A) S ∧
      (∀ i∈S,b i≠0 ∨ i=0) ∧ (∀ i∈S,nodes A i≠1) := by
  classical
  let O := minimumLivingOffUnit A b
  let S := insert (0:Fin 18) O
  let c := nodes A
  obtain ⟨six,grid⟩ := actual_minimum_lost_origin_gaussian_grid strict ho f6 last D F lost
  have inj := (actual_minimum_delayed_visible_living_census strict ho f6 last D F).1
  have alive (i : Fin 18) (io : i∈O) : b i≠0 := mem_physicalLivingSites.mp (Finset.mem_filter.mp io).1
  have off (i : Fin 18) (io : i∈O) : c i≠1 := (Finset.mem_filter.mp io).2
  have c0 : c (0:Fin 18)=0 := by
    have a0 (i : Fin 18) : A 0 i=0 := strict 0 i (Fin.zero_le i)
    simp [c,nodes,Matrix.mulVec,dotProduct,a0]
  have zNonzero (i : Fin 18) (io : i∈O) : c i≠0 := by
    intro z
    have p := (grid (c i)).mpr (Finset.mem_image.mpr ⟨i,io,rfl⟩)
    rw [z,minimum_legendre_six_eval] at p
    norm_num at p
  have originNot : (0:Fin 18)∉O := fun h=>alive 0 h lost
  have seven : S.card=7 := by
    change (insert (0:Fin 18) O).card=7
    rw [Finset.card_insert_of_notMem originNot,show O.card=6 from six]
  refine ⟨S,seven,?_,?_,?_⟩
  · intro i ii j jj eq
    change (1:K)-c i=1-c j at eq
    have same : c i=c j := by
      calc
        c i = 1-(1-c i) := (sub_sub_cancel _ _).symm
        _ = 1-(1-c j) := by rw [eq]
        _ = c j := sub_sub_cancel _ _
    rcases Finset.mem_insert.mp ii with rfl|io <;> rcases Finset.mem_insert.mp jj with rfl|jo
    · rfl
    · exact (zNonzero j jo (same.symm.trans c0)).elim
    · exact (zNonzero i io (same.trans c0)).elim
    · exact inj io jo same
  · intro i hi
    rcases Finset.mem_insert.mp hi with eq|io
    · exact Or.inr eq
    · exact Or.inl (alive i io)
  · intro i hi
    rcases Finset.mem_insert.mp hi with eq|io
    · change c i≠1
      rw [eq,c0]
      exact zero_ne_one
    · exact off i io

end Generic

/-- In the real lost-origin growing visible delayed minimum
chart, only the length-two head remains. All scalar inputs
required by the length-three contradiction are earned. -/
theorem actual_real_minimum_lost_origin_head_length_two
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (lost : b 0=0) {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (Head : MinimumLiveHead A r U w) :
    r=2 ∧ zeroSpace A 3≤U := by
  obtain ⟨core,le⟩ := actual_real_minimum_lost_origin_cubic_core strict ho f6 last D F lost Head
  refine ⟨?_,core⟩
  by_contra n
  have three : r=3 := by have lower:=Head.lengthLower; omega
  subst r
  obtain ⟨S,seven,inj,scores,off⟩ := actual_minimum_lost_origin_has_seven_scores strict ho f6 last D F lost
  obtain ⟨T,four,active⟩ := actual_lost_origin_four_living_h_sites_of_omitted_law strict ho f6 last D F lost
    real_legendre_six_omitted_primitive
  exact actual_minimum_rank_three_seven_scores_false strict ho f6 D F Head core S seven inj scores off T four active

#print axioms actual_minimum_lost_origin_has_seven_scores
#print axioms actual_real_minimum_lost_origin_head_length_two

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
