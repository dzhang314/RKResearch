module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11ClippedMoments

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b v : Fin 18→K}

/-- The original A advance of the clipped profile minus the exact
scalar primitive of P, as a single true linear column map. -/
def rawEightClippedAdvance (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) :
    K[X] →ₗ[K] (Fin 18→K) :=
  (mat A).comp (rawEightOffUnitProfile A b)-(evalNodes A).comp primitive

theorem raw_eight_clipped_advance_apply (P : K[X]) :
    rawEightClippedAdvance A b P=
      mat A (rawEightOffUnitProfile A b P)-evalNodes A (primitive P) := rfl

private theorem raw_eight_clipped_five_scalar_model
    (ho : HasOrder 12 A b) {u : Fin 18→K} (inside : u∈treeSpace A 5) :
    ∃ P : K[X],P.natDegree≤5 ∧ u-evalNodes A P∈zeroSpace A 5 := by
  classical
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at inside
  obtain ⟨_,⟨a,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp inside
  let P : K[X] := ofFn 6 a
  have d : P.natDegree≤5 := Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤6) a)
  have read : evalNodes A P=coeffEval A 5 a := by
    rw [evalNodes_eq_coeffEval A P d]
    apply congrArg (coeffEval A 5)
    funext i
    exact ofFn_coeff_eq_val_of_lt a i.isLt
  exact ⟨P,d,by rwa [read,add_sub_cancel_left]⟩

theorem actual_raw_eight_terminal_column_zero
    (strict : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) {t : Fin 18} (last : LastActive b t) :
    mat A (coordinate (K:=K) t)=0 := by
  funext i
  change row (A i) (coordinate (K:=K) t)=0
  rw [row_coordinate]
  exact strict _ _ (by rw [actual_width_eighteen_last_active_eq_last strict ho last]; exact Fin.le_last _)

/-- Three quiet original ray moments make the actual clipped
advance defect a grade-six pure. This supplies forward
pointwise exactness at living rows, regardless of the signs
or multiplicities of original weights. -/
theorem actual_raw_eight_clipped_advance_six
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    (P : K[X]) (pD : P.natDegree≤5)
    (m0 : rawEightOffUnitMoment A b v 0 P=0) (m1 : rawEightOffUnitMoment A b v 1 P=0)
    (m2 : rawEightOffUnitMoment A b v 2 P=0) :
    rawEightClippedAdvance A b P∈zeroSpace A 6 := by
  classical
  let S := originalOffUnitSignedScores A b
  let χ := rawEightOffUnitProfile A b P
  have hχ := (actual_raw_eight_offunit_profile_credits strict ho f6 last axis raw eight
    vThree outside P m0 m1).2 m2
  obtain ⟨e,e5,term,tm,eq⟩ := Submodule.mem_sup.mp hχ
  obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp tm
  obtain ⟨Q,qD,pay⟩ := raw_eight_clipped_five_scalar_model ho e5
  have pe := raw (zeroSpace_mono A (by decide : 5≤6) pay)
  have six : S.card=6 := (actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).1
  have unit := actual_last_active_E6_axis_is_unit strict ho last axis
  have matchingReads (x : K) (hx : x∈S) : Q.eval x=P.eval x := by
    obtain ⟨i,live,ci⟩ := original_offunit_signed_score_living_witness hx
    have notT : i≠t := by
      intro same
      rw [same,unit] at ci
      have atOne : (1:K)∈S := by rw [ci]; exact hx
      exact one_not_original_offunit_signed_scores atOne
    have col := actual_raw_eight_offunit_profile_at_allowed strict ho f6 last axis raw P i (Or.inr live)
    rw [ite_eq_right notT,ci] at col
    have read := congrFun eq i
    change e i+m*coordinate (K:=K) t i=rawEightOffUnitProfile A b P i at read
    simp only [col,show coordinate (K:=K) t i=0 by simp [coordinate,notT],mul_zero,add_zero] at read
    have pure := (mul_eq_zero.mp (mem_ghostSpace.mp pe i)).resolve_left live
    change e i-evalNodes A Q i=0 at pure
    rw [evalNodes_apply,ci] at pure
    exact (sub_eq_zero.mp pure).symm.trans read
  have eqP : Q=P := by
    have zero : Q-P=0 := by
      by_contra nonzero
      apply nonzero
      apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      · rw [degree_eq_natDegree nonzero,six]
        have d := (natDegree_sub_le Q P).trans (max_le qD pD)
        exact_mod_cast d.trans_lt (by decide : 5<6)
      · intro x hx
        rw [eval_sub,matchingReads x hx,sub_self]
    exact sub_eq_zero.mp zero
  rw [eqP] at pay
  have adv := mat_zeroSpace_charZero A 5 pay
  change mat A (e-evalNodes A P)∈zeroSpace A 6 at adv
  rw [map_sub] at adv
  have close := (zeroSpace A 6).add_mem adv (primitive_defect A P pD)
  rw [sub_add_sub_cancel] at close
  have ae : mat A e=mat A χ := by
    have h := congrArg (mat A) eq
    change mat A (e+m • coordinate (K:=K) t)=mat A χ at h
    rwa [map_add,map_smul,actual_raw_eight_terminal_column_zero strict ho last,smul_zero,add_zero] at h
  rw [ae] at close
  exact close

/-- Two quiet original ray moments make the actual clipped
advance defect a grade-seven pure. The only restored coordinate
is the true last-active unit axis. It never contributes to A. -/
theorem actual_raw_eight_clipped_advance_seven
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    (P : K[X]) (pD : P.natDegree≤5)
    (m0 : rawEightOffUnitMoment A b v 0 P=0) (m1 : rawEightOffUnitMoment A b v 1 P=0) :
    rawEightClippedAdvance A b P∈zeroSpace A 7 := by
  classical
  let χ := rawEightOffUnitProfile A b P
  let g := χ+P.eval 1 • coordinate (K:=K) t-evalNodes A P
  have cχ := (actual_raw_eight_offunit_profile_credits strict ho f6 last axis raw eight
    vThree outside P m0 m1).1
  have gE : g∈treeSpace A 6 :=
    (treeSpace A 6).sub_mem ((treeSpace A 6).add_mem cχ ((treeSpace A 6).smul_mem _ axis))
      (evalNodes_mem_treeSpace A P (pD.trans (by decide)))
  have rawg : g∈ghostSpace b := by
    apply mem_ghostSpace.mpr
    intro i
    by_cases live : b i=0
    · rw [live,zero_mul]
    · have read := actual_raw_eight_offunit_profile_at_allowed strict ho f6 last axis raw P i (Or.inr live)
      change b i*(χ i+P.eval 1*coordinate (K:=K) t i-evalNodes A P i)=0
      by_cases term : i=t
      · subst i
        rw [show χ t=0 by simpa using read,show coordinate (K:=K) t t=1 by simp [coordinate],
          evalNodes_apply,actual_last_active_E6_axis_is_unit strict ho last axis,
          mul_one,zero_add,sub_self,mul_zero]
      · rw [show χ i=P.eval (nodes A i) by simpa only [ite_eq_right term] using read,
          show coordinate (K:=K) t i=0 by simp [coordinate,term],mul_zero,add_zero,
          evalNodes_apply,sub_self,mul_zero]
  have joined : g∈ghostSpace b⊓treeSpace A 6 := Submodule.mem_inf.mpr ⟨rawg,gE⟩
  rw [actual_minimum_literal_axis_raw_origin_free strict ho f6 last axis] at joined
  have gP : g∈zeroSpace A 6 := (Submodule.mem_inf.mp joined).1
  have paid := mat_zeroSpace_charZero A 6 gP
  change mat A (χ+P.eval 1 • coordinate (K:=K) t-evalNodes A P)∈zeroSpace A 7 at paid
  rw [map_sub,map_add,map_smul,actual_raw_eight_terminal_column_zero strict ho last,smul_zero,add_zero] at paid
  have du := zeroSpace_mono A (by decide : 6≤7) (primitive_defect A P pD)
  have final := (zeroSpace A 7).add_mem paid du
  rw [sub_add_sub_cancel] at final
  exact final

#print axioms actual_raw_eight_clipped_advance_six
#print axioms actual_raw_eight_clipped_advance_seven

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
