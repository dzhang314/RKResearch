module
public import ERK12WidthEighteenMinimumQuarticScoreRows
public import ERK12WidthEighteenScoreNoEigen
public import ERK12WidthEighteenMinimumRankThreeQuartic
public import ERK12WidthEighteenMinimumSilentFibrePurity
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem minimum_internal_h_active {i : Fin 18}
    (nz : minimumInternalH A b i≠0) : i≠0 ∧ b i=0 ∧ quadraticSeed A b i≠0 := by
  have atMask : minimumInternalMaskWeights b i=0 := by
    by_contra no
    exact nz (by simp [minimumInternalH,ghostRestrictRow,no])
  have i0 : i≠0 := by
    intro e
    subst i
    simp [minimumInternalMaskWeights] at atMask
  exact ⟨i0,by simpa [minimumInternalMaskWeights,i0] using atMask,
    by simpa only [minimumInternalH,ghostRestrictRow,ite_eq_left atMask] using nz⟩

private theorem degree_lt_five_nat_le {P : K[X]} (degree : P.degree<(5:WithBot ℕ)) :
    P.natDegree≤4 := by
  by_cases zero : P=0
  · simp [zero]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt zero).mpr degree)

/-- On seven distinct genuine scores, the coupled paid quartics w
and Yw have one *shared* missing annihilator row. Their raw
interpolation equality forces that row out, so four active
living marks suffice to make w globally h-silent. -/
theorem actual_minimum_seven_score_quartic_pair_silent
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (S : Finset (Fin 18)) (seven : S.card=7) (inj : Set.InjOn (reflectedClock A) S)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a)
    (w : Fin 18→K) (w4 : w∈zeroSpace A 4) (yw4 : diag (reflectedClock A) w∈zeroSpace A 4) :
    ∀ i,quadraticSeed A b i*w i=0 := by
  let y := reflectedClock A
  let h := quadraticSeed A b
  obtain ⟨γ,γs,γn,γmean,split⟩ := actual_minimum_seven_scores_weighted_quartics
    strict ho f6 D F S seven scores offUnit
  obtain ⟨P,dp,a,ep⟩ := split w w4
  obtain ⟨Q,dq,d,eq⟩ := split (diag y w) yw4
  have p4 := degree_lt_five_nat_le dp
  have q4 := degree_lt_five_nat_le dq
  have xp5 : (X*P).natDegree≤5 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  let R := weightedSites y (minimumInternalH A b)
  have r6 : 6≤R.card := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).2
  have fw (i : Fin 18) : h i*w i=P.eval (y i)*h i+a*γ i := by
    simpa only [diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,weightedEval_apply] using congrFun ep i
  have fy (i : Fin 18) : h i*(y i*w i)=Q.eval (y i)*h i+d*γ i := by
    simpa only [diag_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,weightedEval_apply] using congrFun eq i
  have polynomial : Q=X*P := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero R
    · have degree : (Q-X*P).natDegree≤5 := (natDegree_sub_le _ _).trans (max_le (q4.trans (by decide)) xp5)
      have bound : (Q-X*P).natDegree<R.card := by omega
      exact (degree_le_natDegree (p:=Q-X*P)).trans_lt (by exact_mod_cast bound)
    · intro x hx
      obtain ⟨i,hi,atX⟩ := mem_weightedSites.mp hx
      change y i=x at atX
      obtain ⟨i0,bi,nh⟩ := minimum_internal_h_active hi
      have notScore : i∉S := fun hS=>(scores i hS).elim (fun n=>n bi) i0
      have zero := mem_score_space.mp γs i notScore
      have p := fw i
      have q := fy i
      rw [zero,mul_zero,add_zero] at p q
      have scalar : Q.eval (y i)*h i=(y i*P.eval (y i))*h i := by
        rw [←q,mul_assoc,←p]
        ring
      have atR : Q.eval (y i)=y i*P.eval (y i) := mul_right_cancel₀ nh scalar
      rw [eval_sub,eval_mul,eval_X,←atX,atR,sub_self]
  have aff (i : Fin 18) : (a*y i-d)*γ i=0 := by
    have q := fy i
    rw [polynomial,eval_mul,eval_X] at q
    calc
      (a*y i-d)*γ i = y i*(P.eval (y i)*h i+a*γ i)-
          (y i*P.eval (y i)*h i+d*γ i) := by ring
      _ = 0 := by rw [←fw i,←q]; ring
  obtain ⟨az,_⟩ := score_supported_zero_mean_affine y S inj γ γs γn γmean a d aff
  have pzero : P=0 := by
    by_contra nz
    have p3 : P.natDegree≤3 := by
      rw [polynomial,natDegree_X_mul nz] at q4
      omega
    have bound : P.natDegree<T.card := by omega
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
      ((degree_le_natDegree (p:=P)).trans_lt (by exact_mod_cast bound))
    intro x hx
    obtain ⟨i,bi,off,hn,atX⟩ := active x hx
    change y i=x at atX
    have pure := F.pure_off_unit (zeroSpace_mono A (by decide : 4≤6) w4) bi off
    have p := fw i
    rw [az,zero_mul,add_zero,pure,mul_zero,atX] at p
    exact (mul_eq_zero.mp p.symm).resolve_right hn
  intro i
  have p := fw i
  simp only [pzero,eval_zero,az,zero_mul,add_zero] at p
  exact p

/-- The actual length-three chart is excluded given the seven
genuine distinct off-unit scores and the four already paid
living active marks, with no assumption on raw-clock distinctness. -/
theorem actual_minimum_rank_three_seven_scores_false
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A 3 U w) (core : zeroSpace A 3≤U)
    (S : Finset (Fin 18)) (seven : S.card=7) (inj : Set.InjOn (reflectedClock A) S)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1)
    (T : Finset K) (four : 4≤T.card)
    (active : ∀ a∈T,∃ i : Fin 18,b i≠0 ∧ nodes A i≠1 ∧ quadraticSeed A b i≠0 ∧
      reflectedClock A i=a) : False := by
  obtain ⟨_,w4,cw4,outside⟩ := actual_minimum_rank_three_quartic_reads strict ho f6 Head core
  have d : diag (reflectedClock A) w=w-diag (nodes A) w := by
    funext i
    simp only [diag_apply,Pi.sub_apply]
    change ((1:K)-nodes A i)*w i=_
    ring
  have yw4 : diag (reflectedClock A) w∈zeroSpace A 4 := by
    rw [d]
    exact (zeroSpace A 4).sub_mem w4 cw4
  have silent := actual_minimum_seven_score_quartic_pair_silent strict ho f6 D F S seven inj scores
    offUnit T four active w w4 yw4
  exact outside (actual_minimum_silent_sextic_in_core strict ho F Head
    (zeroSpace_mono A (by decide : 4≤6) w4) silent)

#print axioms actual_minimum_seven_score_quartic_pair_silent
#print axioms actual_minimum_rank_three_seven_scores_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
