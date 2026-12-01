module
public import ERK12WidthEighteenMinimumSevenScoreBasis

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The exact actual E5 support lift. A through-degree-five scalar
vanishing on the h-active score rows has a true numerical column
supported precisely by masking its original score evaluations.
Its model is that same scalar polynomial, not some interpolation
on a different tableau. -/
theorem actual_minimum_seven_scores_lift_masked_quintic
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (S : Finset (Fin 18)) (seven : S.card=7)
    (injective : Set.InjOn (nodes A) S)
    (scores : ∀ i∈S,b i≠0 ∨ i=0) (offUnit : ∀ i∈S,nodes A i≠1)
    (P : K[X]) (degree : P.natDegree≤5)
    (vanish : ∀ i∈S,quadraticSeed A b i≠0 → P.eval (nodes A i)=0) :
    scorePad S (evalNodes A P)∈treeSpace A 5 ∧
      scorePad S (evalNodes A P)-evalNodes A P∈zeroSpace A 5 := by
  classical
  let v := scorePad S (evalNodes A P)
  obtain ⟨γ,γSupport,_,γPoly,full⟩ := actual_minimum_seven_score_annihilator_basis
    strict ho f6 D F S seven scores offUnit
  have γRead : row v γ=0 := by
    rw [row_apply,dotProduct_comm,←row_apply]
    change row γ (scorePad S (evalNodes A P))=0
    rw [row_score_pad_eq γSupport]
    apply mem_annih.mp γPoly
    rw [evalNodes_eq_coeffEval A P degree]
    exact LinearMap.mem_range_self _ _
  have hRead (u : Fin 18→K) (hu : u∈weightedBand (reflectedClock A) (quadraticSeed A b) 5) :
      row v u=0 := by
    obtain ⟨Q,_,rfl⟩ := mem_weightedBand.mp hu
    simp only [row_apply,dotProduct,weightedEval_apply,v,score_pad_at,evalNodes_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases has : i∈S
    · by_cases zero : quadraticSeed A b i=0
      · rw [zero,mul_zero,mul_zero]
      · rw [ite_eq_left has,vanish i has zero,zero_mul]
    · rw [ite_eq_right has,zero_mul]
  have lRead (u : Fin 18→K) (hu : u∈(zeroSpace A 5).map (diag b)) :
      row v u=0 := by
    simp only [row_apply,dotProduct,v,score_pad_at,evalNodes_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases has : i∈S
    · rw [F.weightedUnit u hu i (offUnit i has),mul_zero]
    · rw [ite_eq_right has,zero_mul]
  have inE : v∈treeSpace A 5 := by
    rw [←annih_annih (treeSpace A 5)]
    apply mem_annih.mpr
    intro u hu
    rw [full] at hu
    obtain ⟨a,ha,g,hg,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨h,hh,l,hl,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hg
    rw [map_add,map_add,map_smul,hRead h hh,lRead l hl,γRead,zero_add,smul_zero,zero_add]
  refine ⟨inE,?_⟩
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at inE
  obtain ⟨_,⟨c,rfl⟩,d,hd,same⟩ := Submodule.mem_sup.mp inE
  let Q := ofFn 6 c
  have dQ : Q.natDegree≤5 := Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) c)
  have eqCoeffs : evalNodes A Q=coeffEval A 5 c := by
    rw [evalNodes_eq_coeffEval A Q dQ]
    change coeffEval A 5 (toFn 6 Q) = coeffEval A 5 c
    rw [show toFn 6 Q=c from toFn_comp_ofFn_eq_id _ _]
  let T := S.image (nodes A)
  have tc : T.card=7 := (Finset.card_image_of_injOn injective).trans seven
  have deg : (Q-P).degree < (T.card:WithBot ℕ) := by
    have bound : (Q-P).natDegree≤5 := (natDegree_sub_le _ _).trans (max_le dQ degree)
    have small : (Q-P).natDegree<T.card := by omega
    exact (degree_le_natDegree (p:=Q-P)).trans_lt (by exact_mod_cast small)
  have equality : Q=P := sub_eq_zero.mp (eq_zero_of_degree_lt_of_eval_finset_eq_zero T deg (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have scalar := congrFun same i
    rw [Pi.add_apply,←eqCoeffs,evalNodes_apply,
      minimum_visible_quintic_score_pure_zero strict F hd (scores i hi) (offUnit i hi),add_zero] at scalar
    have vi : v i=P.eval (nodes A i) := by
      simp [v,score_pad_at,hi,evalNodes_apply]
    rw [eval_sub,scalar,vi,sub_self]))
  change v-evalNodes A P∈zeroSpace A 5
  rw [←same,←eqCoeffs,equality,add_comm,add_sub_cancel_right]
  exact hd

#print axioms actual_minimum_seven_scores_lift_masked_quintic

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
