module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11RayBand
public import ERK12NativeCardinalDegree

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem raw_eight_original_block_clock_mass
    (x : K) (w : Fin 18→K) :
    originalAllowedBlockMass A b x (diag (reflectedClock A) w)=
      (1-x)*originalAllowedBlockMass A b x w := by
  unfold originalAllowedBlockMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change ((1:K)-nodes A i)*w i=(1-x)*w i
  rw [(mem_originalAllowedClockPool.mp hi).2]

private theorem raw_eight_quintic_model
    (ho : HasOrder 12 A b) {g : Fin 18→K} (g5 : g∈treeSpace A 5) :
    ∃ P : K[X],P.natDegree≤5 ∧ g-evalNodes A P∈zeroSpace A 5 := by
  classical
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at g5
  obtain ⟨_,⟨a,rfl⟩,p,hp,rfl⟩ := Submodule.mem_sup.mp g5
  let P : K[X] := ofFn 6 a
  have d : P.natDegree≤5 := Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤6) a)
  have evaluated : evalNodes A P=coeffEval A 5 a := by
    rw [evalNodes_eq_coeffEval A P d]
    apply congrArg (coeffEval A 5)
    funext i
    exact ofFn_coeff_eq_val_of_lt a i.isLt
  exact ⟨P,d,by rwa [evaluated,add_sub_cancel_left]⟩

private theorem raw_eight_offunit_six_values_ray
    (S : Finset K) (six : S.card=6) {P : K[X]} (deg : P.natDegree≤5)
    (vanish : ∀ x∈S,P.eval x=0) :
    P=0 := by
  by_contra nz
  apply nz
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
  · rw [degree_eq_natDegree nz,six]
    exact_mod_cast deg.trans_lt (by decide : 5<6)
  · exact vanish

/-- Every genuine outside step-three ray must have a nonzero
original allowed mass on every nonzero fixed interior clock.
If a block were quiet, its **whole original allowed indicator**
would lie in E5 plus just the terminal coordinate. The literal
diagonal quintic cardinal primitive would then be nonzero at
its first allowed stage, contradicting strictness. -/
theorem actual_minimum_literal_raw_eight_cut11_nonzero_interior_mass
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {v : Fin 18→K} (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    {g : K} (g0 : g≠0) (root : originalLobattoClockD g=0) :
    originalAllowedBlockMass A b g v≠0 := by
  classical
  intro silent
  let L := minimumLiteralAllowedDual A b
  let Y := diag (reflectedClock A)
  let χ := originalAllowedBlockColumn A b g
  let S := originalOffUnitSignedScores A b
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  have six : S.card=6 := grid.1
  have gScore : g∈S := (grid.2 g).mpr (Or.inr root)
  have ls : L.map Y≤L := actual_minimum_literal_raw_allowed_dual_invariant strict ho f6 last axis raw
  have yv : originalAllowedBlockMass A b g (Y v)=0 := by
    change originalAllowedBlockMass A b g (diag (reflectedClock A) v)=0
    rw [raw_eight_original_block_clock_mass,silent,mul_zero]
  have yyv : originalAllowedBlockMass A b g (Y (Y v))=0 := by
    change originalAllowedBlockMass A b g (diag (reflectedClock A) (Y v))=0
    rw [raw_eight_original_block_clock_mass,yv,mul_zero]
  have band := (actual_minimum_literal_raw_eight_cut11_ray_band strict ho f6 last axis raw eight
    vThree outside).2.2.1
  have no (w : Fin 18→K) (hw : w∈primitiveBack A b 5) : row w χ=0 := by
    change primitiveBack A b 5=((L⊔(K ∙ v))⊔(K ∙ Y v))⊔(K ∙ Y (Y v)) at band
    rw [band] at hw
    obtain ⟨u,hu,a,ha,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u',hu',c,hc,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨l,hl,d,hd,rfl⟩ := Submodule.mem_sup.mp hu'
    obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp hd
    obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hc
    obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp ha
    change row (l+m • v+n • Y v+p • Y (Y v)) (originalAllowedBlockColumn A b g)=0
    rw [←original_allowed_block_mass_paired_column]
    simp only [original_allowed_block_mass_add,original_allowed_block_mass_smul,
      original_allowed_dual_block_mass_zero ls g hl,silent,yv,yyv,mul_zero,add_zero]
  have exact5 := actual_minimum_literal_raw_eight_cut11_primitive_five_annihilator strict ho f6 last axis raw eight
    vThree outside
  have represented : χ∈treeSpace A 5⊔(K ∙ coordinate (K:=K) t) := by
    rw [←annih_annih (treeSpace A 5⊔(K ∙ coordinate (K:=K) t)),←exact5]
    apply mem_annih.mpr
    intro w hw
    rw [row_apply,dotProduct_comm,←row_apply]
    exact no w hw
  obtain ⟨e,e5,term,tm,eq⟩ := Submodule.mem_sup.mp represented
  obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp tm
  obtain ⟨P,degree,pure⟩ := raw_eight_quintic_model ho e5
  have rawFive := raw (zeroSpace_mono A (by decide : 5≤6) pure)
  have point (x : K) (hx : x∈S) : P.eval x=(if x=g then 1 else 0) := by
    obtain ⟨i,live,cx⟩ := original_offunit_signed_score_living_witness hx
    have u := actual_last_active_E6_axis_is_unit strict ho last axis
    have ne : i≠t := by
      intro same
      rw [same,u] at cx
      have atOne : (1:K)∈S := by rw [cx]; exact hx
      exact one_not_original_offunit_signed_scores atOne
    have eVal : e i=P.eval x := by
      have h0 := (mul_eq_zero.mp (mem_ghostSpace.mp rawFive i)).resolve_left live
      change e i-evalNodes A P i=0 at h0
      rw [evalNodes_apply,cx] at h0
      exact sub_eq_zero.mp h0
    have read := congrFun eq i
    have rhs : χ i=if x=g then 1 else 0 := by
      simp [χ,originalAllowedBlockColumn,mem_originalAllowedClockPool,live,cx]
    change e i+m*coordinate (K:=K) t i=χ i at read
    simpa [eVal,rhs,coordinate,ne] using read
  let Q := cardinalInput g
  have Qd : Q.natDegree≤5 := cardinal_input_degree g
  have Qother (x : K) (hx : x∈S) (ne : x≠g) : Q.eval x=0 := by
    rcases (grid.2 x).mp hx with zero|fixed
    · rw [zero]; exact cardinal_input_anchored g
    · exact cardinal_input_other_zero g x ne root fixed
  let D : K[X] := Polynomial.C (Q.eval g)*P-Q
  have Ddeg : D.natDegree≤5 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using degree))
    · exact Qd
  have Dz : D=0 := raw_eight_offunit_six_values_ray S six Ddeg (by
    intro x hx
    simp only [D,eval_sub,eval_mul,eval_C]
    rw [point x hx]
    by_cases same : x=g
    · rw [same,ite_eq_left rfl,mul_one,sub_self]
    · rw [ite_eq_right same,mul_zero,Qother x hx same,sub_zero])
  have Qeq : Polynomial.C (Q.eval g)*P=Q := sub_eq_zero.mp Dz
  have Qprim : (primitive Q).eval g≠0 := cardinal_input_primitive_nonzero g g root root
  obtain ⟨i,live,cg⟩ := original_offunit_signed_score_living_witness gScore
  have pool : (originalAllowedClockPool A b g).Nonempty :=
    ⟨i,mem_originalAllowedClockPool.mpr ⟨Or.inr live,cg⟩⟩
  let j := (originalAllowedClockPool A b g).min' pool
  obtain ⟨allow,jg⟩ := mem_originalAllowedClockPool.mp ((originalAllowedClockPool A b g).min'_mem pool)
  have jl : b j≠0 := allow.resolve_left (by
    intro j0
    have c0 : nodes A (0:Fin 18)=0 := by
      simp [nodes,Matrix.mulVec,dotProduct,fun k=>strict 0 k (Fin.zero_le k)]
    exact g0 (jg.symm.trans ((congrArg (nodes A) j0).trans c0)))
  have tap : mat A χ j=0 := original_allowed_block_tap_zero_before strict
    (fun k hk=>(originalAllowedClockPool A b g).min'_le k hk)
  have tZero : mat A (coordinate (K:=K) t)=0 := by
    funext k
    change row (A k) (coordinate (K:=K) t)=0
    rw [row_coordinate]
    exact strict _ _ (by rw [actual_width_eighteen_last_active_eq_last strict ho last]; exact Fin.le_last _)
  have tapE : mat A e j=0 := by
    have eTap := congrFun (congrArg (mat A) eq) j
    rw [map_add,map_smul,tZero,smul_zero,add_zero] at eTap
    rwa [tap] at eTap
  have pure6 : mat A e-evalNodes A (primitive P)∈zeroSpace A 6 := by
    have h := mat_zeroSpace_charZero A 5 pure
    change mat A (e-evalNodes A P)∈zeroSpace A 6 at h
    rw [map_sub] at h
    have paid := (zeroSpace A 6).add_mem h (primitive_defect A P degree)
    rwa [sub_add_sub_cancel] at paid
  have truth := (mul_eq_zero.mp (mem_ghostSpace.mp (raw pure6) j)).resolve_left jl
  change mat A e j-evalNodes A (primitive P) j=0 at truth
  rw [tapE,evalNodes_apply,jg,zero_sub,neg_eq_zero] at truth
  apply Qprim
  rw [←Qeq,←smul_eq_C_mul,map_smul,eval_smul,truth,smul_zero]

#print axioms actual_minimum_literal_raw_eight_cut11_nonzero_interior_mass

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
