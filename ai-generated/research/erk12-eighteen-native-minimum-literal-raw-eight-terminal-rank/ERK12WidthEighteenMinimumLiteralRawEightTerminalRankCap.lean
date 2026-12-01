module
public import ERK12WidthEighteenMinimumLiteralRawEightNonalignment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual last-active E6 coordinate axis in the entirely raw
chart is not already a genuine E5 column. Its degree-five model
would have six distinct original living off-unit roots, but
its last-active value would be one. -/
theorem actual_minimum_literal_entire_raw_axis_not_in_five
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    coordinate (K:=K) t∉treeSpace A 5 := by
  classical
  let S := originalOffUnitSignedScores A b
  have scores : S.card=6 :=
    (actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).1
  have unit := actual_last_active_E6_axis_is_unit strict ho last axis
  intro inc
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at inc
  obtain ⟨v,⟨a,ea⟩,g,hg,eq⟩ := Submodule.mem_sup.mp inc
  let P : K[X] := ofFn 6 a
  have degree : P.natDegree ≤ 5 :=
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤6) a)
  have read : evalNodes A P=coeffEval A 5 a := by
    rw [evalNodes_eq_coeffEval A P degree]
    apply congrArg (coeffEval A 5)
    funext i
    exact ofFn_coeff_eq_val_of_lt a i.isLt
  rw [←ea,←read] at eq
  have rawg : g∈ghostSpace b := raw (zeroSpace_mono A (by decide : 5≤6) hg)
  have point (i : Fin 18) (live : b i≠0) : P.eval (nodes A i)=coordinate (K:=K) t i := by
    have silent : g i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp rawg i)).resolve_left live
    have e := congrFun eq i
    simpa only [Pi.add_apply,evalNodes_apply,silent,add_zero] using e
  have root (x : K) (hx : x∈S) : P.eval x=0 := by
    obtain ⟨i,live,atX⟩ := original_offunit_signed_score_living_witness hx
    have ne : i≠t := by
      intro same
      rw [same,unit] at atX
      have atOne : (1:K)∈S := by rw [atX]; exact hx
      exact one_not_original_offunit_signed_scores atOne
    have e := point i live
    rw [atX] at e
    simpa [coordinate,ne] using e
  have zero : P=0 := by
    by_contra nz
    apply nz
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · rw [degree_eq_natDegree nz,scores]
      exact_mod_cast degree.trans_lt (by decide : 5<6)
    · exact root
  have lastRead := point t last.live
  simp [zero,coordinate] at lastRead

/-- An absent E5 terminal axis costs one row dimension even for
the fifth reverse flag. This cutoff uses the true original
LastActive; no terminal read is stripped from a reduced tableau. -/
theorem actual_minimum_literal_raw_eight_primitive_five_rank_cap
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8) :
    finrank K (primitiveBack A b 5)≤6 := by
  have outside := actual_minimum_literal_entire_raw_axis_not_in_five strict ho f6 last axis raw
  have first := actual_minimum_literal_entire_raw_eight_alignment strict ho f6 last axis raw eight
  have inside : primitiveBack A b 5≤zeroAt (annih (treeSpace A 5)) t := by
    intro w hw
    exact mem_zeroAt.mpr ⟨primitiveBack_annih ho 5 5 (by decide) hw,
      mem_tailZero.mp (last.primitiveBack_tail strict first 5 hw) t le_rfl⟩
  have sz := Submodule.finrank_mono inside
  have debit := finrank_zeroAt_annih (treeSpace A 5) t outside
  have d := finrank_annih (treeSpace A 5)
  rw [Fintype.card_fin] at d
  change WidthTreeRank A 5+finrank K (annih (treeSpace A 5))=18 at d
  rw [(actual_width_eighteen_frame strict ho).numerical5,
    actual_width18_quintic_pure_rank_five strict ho] at d
  omega

#print axioms actual_minimum_literal_entire_raw_axis_not_in_five
#print axioms actual_minimum_literal_raw_eight_primitive_five_rank_cap

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
