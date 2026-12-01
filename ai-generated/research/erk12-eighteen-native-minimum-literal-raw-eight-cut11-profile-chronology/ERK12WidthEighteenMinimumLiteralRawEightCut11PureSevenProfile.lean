module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11ClippedAdvance

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair ERK12.ProtectedPools RKCert.Endpoint
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem raw_eight_six_allowed_equal
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) {d : Fin 18→K} (d6 : d∈treeSpace A 6)
    {i j : Fin 18} (ia : i=0 ∨ b i≠0) (ja : j=0 ∨ b j≠0)
    (same : nodes A i=nodes A j) : d i=d j := by
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at d6
  obtain ⟨_,⟨a,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp d6
  have z (k : Fin 18) (h : k=0 ∨ b k≠0) : u k=0 := by
    rcases h with rfl|live
    · exact LinearMap.mem_ker.mp (origin_zeroSpace strict 6 hu)
    · exact (mul_eq_zero.mp (mem_ghostSpace.mp (raw hu) k)).resolve_left live
  have r : coeffEval A 6 a i=coeffEval A 6 a j := by
    simp only [coeffEval_apply,Finset.sum_apply,Pi.smul_apply,normTree_clockTree,same]
  simp only [Pi.add_apply,z i ia,z j ja,add_zero,r]

/-- Clock-tight genuine E7 columns are pointwise constant on
equal-clock allowed rows, including a possibly raw origin.
No statement is made about a general internal raw peer. -/
theorem actual_raw_eight_cut11_seven_allowed_equal
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11)
    {d : Fin 18→K} (d7 : d∈treeSpace A 7)
    {i j : Fin 18} (ia : i=0 ∨ b i≠0) (ja : j=0 ∨ b j≠0)
    (same : nodes A i=nodes A j) : d i=d j := by
  rw [(actual_minimum_literal_raw_eight_cut11_grade_seven strict ho f6 last axis raw eight E cut).2.2] at d7
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp d7
  have y : reflectedClock A i=reflectedClock A j := by
    change (1:K)-nodes A i=1-nodes A j
    rw [same]
  simp only [Pi.add_apply,diag_apply,
    raw_eight_six_allowed_equal strict ho raw hu ia ja same,
    raw_eight_six_allowed_equal strict ho raw hw ia ja same,y]

/-- Literal unit terminal makes the primitive of the true XD
model a grade-seven pure. Its value at one is the actual 1/42,
while its value at the literal origin is zero. -/
theorem actual_raw_eight_terminal_primitive_alias
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    evalNodes A (primitive ((X:K[X])*fixedLobattoFive K))∈zeroSpace A 7 ∧
      (primitive ((X:K[X])*fixedLobattoFive K)).eval 1=1/42 := by
  let P : K[X] := X*fixedLobattoFive K
  have d : P.natDegree≤6 := by
    have e : P.natDegree≤(X:K[X]).natDegree+(fixedLobattoFive K).natDegree := natDegree_mul_le
    rw [natDegree_X] at e
    have f := fixed_lobatto_five_natDegree_le (K:=K)
    omega
  have eq : evalNodes A P=unitSixModel A := by
    funext i
    rw [evalNodes_apply,unitSixModel_at]
    simp only [P,eval_mul,eval_X,fixed_lobatto_five_eval,originalLobattoClockD]
  obtain ⟨_,weight,_⟩ := actual_minimum_literal_axis_entire_raw_model strict ho f6 last axis raw
  have scaled : (42:K)*b t=1 := by rw [weight]; norm_num
  have pure := actual_last_active_E6_axis_model strict ho last axis
  rw [scaled,one_smul,←eq] at pure
  have adv := mat_zeroSpace_charZero A 6 pure
  change mat A (coordinate (K:=K) t-evalNodes A P)∈zeroSpace A 7 at adv
  rw [map_sub,actual_raw_eight_terminal_column_zero strict ho last,zero_sub] at adv
  have jp : evalNodes A (primitive P)∈zeroSpace A 7 := by
    have e := (zeroSpace A 7).sub_mem ((zeroSpace A 7).neg_mem adv) (primitive_defect A P d)
    rwa [neg_neg,sub_sub_cancel] at e
  have m := paid_unitSixModel_probe ho (0:Fin 6)
  rw [←eq] at m
  change probe A b 0 (evalNodes A P) = 1/42 at m
  rw [probe_evalNodes ho P 0 (by omega),pow_zero,one_mul] at m
  exact ⟨jp,m⟩

private theorem raw_eight_quartic_interior_read (T : Finset K) (nT : T.card=5)
    {t : Fin 18} {f : Fin 18→K} (ft : f t=0)
    (zeroRead : ∀ j : Fin 18,b j≠0 → nodes A j=0 → f j=0)
    (inside : ∀ j : Fin 18,j≠t → b j≠0 → nodes A j≠0 → nodes A j∈T)
    (eqRead : ∀ {i j : Fin 18},(i=0 ∨ b i≠0) → (j=0 ∨ b j≠0) →
      nodes A i=nodes A j → f i=f j)
    (weight : diag b f∈annih (treeSpace A 4))
    (signed : ∀ x∈T,originalAllowedBlockMass A b x b≠0)
    {i : Fin 18} (ia : i=0 ∨ b i≠0) (hi : nodes A i∈T) :
    f i=0 := by
  classical
  let x := nodes A i
  have xT : x∈T := hi
  let D : K[X] := nodalHull (T.erase x)
  have d4 : D.natDegree≤4 := by
    change (nodalHull (T.erase x)).natDegree≤4
    rw [natDegree_nodalHull,Finset.card_erase_of_mem xT,nT]
  have Dx : D.eval x≠0 := by
    simp only [D,nodalHull,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun z hz=>sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm)
  have value : (∑ j : Fin 18,b j*f j*D.eval (nodes A j))=0 := by
    have h := mem_annih.mp weight (evalNodes A D) (evalNodes_mem_treeSpace A D d4)
    simpa only [row_apply,dotProduct,diag_apply,evalNodes_apply] using h
  let G := originalAllowedClockPool A b x
  have spread (j : Fin 18) (_ : j∈Finset.univ) (noj : j∉G) :
      b j*f j*D.eval (nodes A j)=0 := by
    by_cases bj : b j=0
    · rw [bj,zero_mul,zero_mul]
    by_cases jt : j=t
    · rw [jt,ft,mul_zero,zero_mul]
    by_cases cj : nodes A j=0
    · rw [zeroRead j bj cj,mul_zero,zero_mul]
    have n : nodes A j≠x := fun e=>noj (mem_originalAllowedClockPool.mpr ⟨Or.inr bj,e⟩)
    have d0 : D.eval (nodes A j)=0 :=
      nodalHull_eval_of_mem (Finset.mem_erase.mpr ⟨n,inside j jt bj cj⟩)
    rw [d0,mul_zero]
  have collapse : (∑ j∈G,b j*f j*D.eval (nodes A j))=
      (originalAllowedBlockMass A b x b*f i)*D.eval x := by
    unfold originalAllowedBlockMass
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨ja,same⟩ := mem_originalAllowedClockPool.mp hj
    have pair : f j=f i := eqRead ja ia same
    rw [pair,same]
  have s := Finset.sum_subset (Finset.subset_univ G) spread
  rw [collapse,value] at s
  exact (mul_eq_zero.mp ((mul_eq_zero.mp s).resolve_right Dx)).resolve_left (signed x xT)

/-- Every genuine E7 pure in this actual cut-11 chart has a
one-dimensional profile on the complete allowed scores:
origin is zero and the five ordinary probes determine the
five interior values from the true unit coordinate. -/
theorem actual_raw_eight_cut11_pure_seven_profile
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=11)
    {u : Fin 18→K} (u7 : u∈zeroSpace A 7) :
    ∃ a : K,∀ i : Fin 18,i=0 ∨ b i≠0 →
      u i=a*(primitive ((X:K[X])*fixedLobattoFive K)).eval (nodes A i) := by
  classical
  let P : K[X] := primitive ((X:K[X])*fixedLobattoFive K)
  let a := u t/P.eval 1
  let f := u-a • evalNodes A P
  have ⟨jp,read⟩ := actual_raw_eight_terminal_primitive_alias strict ho f6 last axis raw
  have p0 : P.eval 1≠0 := by
    change P.eval 1=1/42 at read
    rw [read]
    norm_num
  have fp : f∈zeroSpace A 7 := (zeroSpace A 7).sub_mem u7 ((zeroSpace A 7).smul_mem a jp)
  have f0 : f 0=0 := LinearMap.mem_ker.mp (origin_zeroSpace strict 7 fp)
  have ft : f t=0 := by
    change u t-(u t/P.eval 1)*evalNodes A P t=0
    rw [evalNodes_apply,actual_last_active_E6_axis_is_unit strict ho last axis,
      div_mul_cancel₀ _ p0,sub_self]
  have eqRead {i j : Fin 18} (ia : i=0 ∨ b i≠0) (ja : j=0 ∨ b j≠0)
      (same : nodes A i=nodes A j) : f i=f j :=
    actual_raw_eight_cut11_seven_allowed_equal strict ho f6 last axis raw eight E cut
      (zeroSpace_le_treeSpace A 7 fp) ia ja same
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun k=>strict 0 k (Fin.zero_le k)]
  have zeroRead (i : Fin 18) (ia : i=0 ∨ b i≠0) (ci : nodes A i=0) : f i=0 :=
    (eqRead ia (Or.inl rfl) (ci.trans c0.symm)).trans f0
  let S := originalOffUnitSignedScores A b
  let T := S.erase 0
  have grid := actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw
  have zeroS : (0:K)∈S := (grid.2 0).mpr (Or.inl rfl)
  have nT : T.card=5 := by
    change (S.erase 0).card=5
    rw [Finset.card_erase_of_mem zeroS,show S.card=6 from grid.1]
  obtain ⟨_,_,living⟩ := actual_minimum_literal_axis_entire_raw_clock_support strict ho f6 last axis raw
  have inside (i : Fin 18) (notT : i≠t) (bi : b i≠0) (nonzero : nodes A i≠0) : nodes A i∈T :=
    Finset.mem_erase.mpr ⟨nonzero,(grid.2 _).mpr (by simpa only [originalLobattoClockD] using (living i notT bi).2)⟩
  have weight : diag b f∈annih (treeSpace A 4) :=
    paid_pure_weighted_image (m:=7) (n:=4) ho (by decide) (Submodule.mem_map_of_mem fp)
  have signed (x : K) (hx : x∈T) : originalAllowedBlockMass A b x b≠0 :=
    original_allowed_block_weight_ne_zero_of_offunit_score (Finset.mem_erase.mp hx).2
  have reads (i : Fin 18) (ia : i=0 ∨ b i≠0) : f i=0 := by
    by_cases isEnd : i=t
    · exact isEnd.symm ▸ ft
    by_cases clock0 : nodes A i=0
    · exact zeroRead i ia clock0
    have ib : b i≠0 := ia.resolve_left (fun zi=>clock0 (by simpa only [zi] using c0))
    exact raw_eight_quartic_interior_read T nT ft (fun j bj c=>zeroRead j (Or.inr bj) c)
      inside (fun {_ _}=>eqRead) weight signed ia (inside i isEnd ib clock0)
  refine ⟨a,?_⟩
  intro i ia
  have h := reads i ia
  change u i-a*evalNodes A P i=0 at h
  rw [evalNodes_apply] at h
  exact sub_eq_zero.mp h

#print axioms actual_raw_eight_cut11_seven_allowed_equal
#print axioms actual_raw_eight_terminal_primitive_alias
#print axioms actual_raw_eight_cut11_pure_seven_profile

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
