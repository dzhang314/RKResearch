module

public import ERK12WidthEighteenCyclicLatestCoreOrder
public import ERK12WidthEighteenCyclicOpeningCore

@[expose] public section

/-! # The third quiet cyclic core is physical stage four or five -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.Endpoint RKCert.OneEscape
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem no_later_row_with_only_origin_receipt
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {i : Fin 18} (later : 0 < i)
    (onlyOrigin : ∀ j : Fin 18,j≠0 → A i j=0)
    (qzero : monomialStageDefect A 1 i=0) : False := by
  have irow (v : Fin 18→K) : mat A v i=A i 0*v 0 := by
    change (∑ j : Fin 18,A i j*v j)=_
    rw [Finset.sum_eq_single (0:Fin 18)]
    · intro j _ hz
      rw [onlyOrigin j hz,zero_mul]
    · simp
  have c0 : nodes A 0=0 := by
    change (∑ j : Fin 18,A 0 j*1)=0
    exact Finset.sum_eq_zero (fun j _=>by rw [strict _ _ (Fin.zero_le j),zero_mul])
  have ai : mat A (nodes A) i=0 := by rw [irow,c0,mul_zero]
  have qform : monomialStageDefect A 1 i=2*mat A (nodes A) i-(nodes A i)^2 := by
    simp [monomialStageDefect,pow_one]
  rw [qform,ai,mul_zero,zero_sub,neg_eq_zero] at qzero
  have ci : nodes A i=0 := by by_contra n; exact pow_ne_zero 2 n qzero
  change mat A (1:Fin 18→K) i=0 at ci
  rw [irow,Pi.one_apply,mul_one] at ci
  have same (j : Fin 18) : A 0 j=A i j := by
    rw [strict _ _ (Fin.zero_le j)]
    by_cases hj : j=0
    · subst j
      exact ci.symm
    · exact (onlyOrigin j hj).symm
  obtain ⟨D,v,st,h⟩ := exists_merge_equal_rows (n:=17) strict ho later same
  exact (by decide : ¬18≤17) (h.erk_order_twelve_stages_field st)

/-- Together with the original second and third stages, the last quiet
raw core site lies at original stage 4 or 5 (zero-based indices 3 or 4).
This is strict physical chronology, independent of the visible mask or
any assumed total of original zero weights. -/
theorem actual_minimum_cyclic_rank_two_third_core_four_or_five
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (H : MinimumLiveHead A 2 U w) :
    ∃ k : Fin 18,(k=3 ∨ k=4) ∧ b k=0 ∧ firstSeed A b k=0 ∧
      ∀ j : Fin 18,j≠0 → b j=0 → firstSeed A b j=0 → j≤k := by
  classical
  let a := cyclicInternalNullWeights A b
  let S := physicalZeroSites a
  obtain ⟨mask,sRank⟩ := actual_minimum_cyclic_literal_core strict ho f6
    nonaligned noEigen escape H
  have S3 : S.card=3 := by
    change finrank K U=S.card at sRank
    have f := H.rank
    omega
  obtain ⟨b1,g1,b2,g2⟩ := actual_minimum_cyclic_rank_two_opening_core strict ho f6
    nonaligned noEigen escape H
  obtain ⟨k,k0,bk,gk,latest,_⟩ := actual_minimum_cyclic_rank_two_latest_core_count
    strict ho f6 nonaligned noEigen escape H
  have a1 : a 1=0 := (cyclic_internal_null_weights_zero 1).mpr ⟨by decide,b1,g1⟩
  have a2 : a 2=0 := (cyclic_internal_null_weights_zero 2).mpr ⟨by decide,b2,g2⟩
  have mk : k∈S := mem_physicalZeroSites.mpr
    ((cyclic_internal_null_weights_zero k).mpr ⟨k0,bk,gk⟩)
  have kAfter : (2:Fin 18)<k := by
    by_contra! h
    have sub : S⊆({1,2}:Finset (Fin 18)) := by
      intro j hj
      obtain ⟨j0,bj,gj⟩ := (cyclic_internal_null_weights_zero j).mp (mem_physicalZeroSites.mp hj)
      have jle : j≤(2:Fin 18) := (latest j j0 bj gj).trans h
      have no0 : j.val≠0 := fun e=>j0 (Fin.ext e)
      change j.val≤2 at jle
      have two : j.val=1 ∨ j.val=2 := by omega
      rcases two with eq|eq
      · rw [show j=(1:Fin 18) from Fin.ext eq]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext eq))
    have ct := Finset.card_le_card sub
    have two : ({1,2}:Finset (Fin 18)).card=2 := by decide
    rw [S3,two] at ct
    omega
  refine ⟨k,?_,bk,gk,latest⟩
  by_contra bad
  have after5 : (4:Fin 18)<k := by
    have no3 : k.val≠3 := fun e=>bad (Or.inl (Fin.ext e))
    have no4 : k.val≠4 := fun e=>bad (Or.inr (Fin.ext e))
    change 2<k.val at kAfter
    change 4<k.val
    omega
  have outside (i : Fin 18) (i1 : i≠1) (i2 : i≠2) (ik : i<k) : a i≠0 := by
    intro ai
    let T : Finset (Fin 18) := {1,2,i,k}
    have sub : T⊆S := by
      intro j hj
      change j∈({1,2,i,k}:Finset (Fin 18)) at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact mem_physicalZeroSites.mpr a1
      · exact mem_physicalZeroSites.mpr a2
      · exact mem_physicalZeroSites.mpr ai
      · exact mk
    have k1 : k≠1 := by
      intro z
      have nz : (4:Fin 18)<(1:Fin 18) := z ▸ after5
      exact (by decide : ¬(4:Fin 18)<(1:Fin 18)) nz
    have k2 : k≠2 := by
      intro z
      have nz : (4:Fin 18)<(2:Fin 18) := z ▸ after5
      exact (by decide : ¬(4:Fin 18)<(2:Fin 18)) nz
    have t4 : T.card=4 := by
      change ({1,2,i,k}:Finset (Fin 18)).card=4
      simp [Finset.card_insert_of_notMem,i1.symm,i2.symm,k1.symm,k2.symm,ne_of_lt ik,
        show (1:Fin 18)≠2 by decide]
    have h := Finset.card_le_card sub
    rw [t4,S3] at h
    omega
  have a3 : a 3≠0 := outside 3 (by decide) (by decide) ((by decide : (3:Fin 18)<4).trans after5)
  have a4 : a 4≠0 := outside 4 (by decide) (by decide) after5
  obtain ⟨F3,_,_,F4⟩ := actual_minimum_cyclic_rank_two_quartic_four strict ho f6
    nonaligned noEigen escape H
  have wIn4 : w∈zeroSpace A 4 := by
    rw [F4]
    exact (show K∙w≤U⊔K∙w from le_sup_right) (Submodule.mem_span_singleton_self _)
  have wOrigin : w 0=0 := origin_zeroSpace strict 4 wIn4
  have vanishU (i : Fin 18) (off : a i≠0) {v : Fin 18→K} (vU : v∈U) : v i=0 := by
    rw [mask] at vU
    exact (mul_eq_zero.mp (mem_ghostSpace.mp vU i)).resolve_left off
  have vanish5 (i : Fin 18) (off : a i≠0) (wz : w i=0) {v : Fin 18→K}
      (v5 : v∈zeroSpace A 5) : v i=0 := by
    rw [H.five] at v5
    obtain ⟨u,hu,P,_,e⟩ := HeadFiber.exists_poly v5
    rw [e,Pi.add_apply,vanishU i off hu,weightedEval_apply,wz,mul_zero,zero_add]
  have noCoreTap (j : Fin 18) (off : a j≠0) (wz : w j=0)
      (i : Fin 18) (az : a i=0) : A j i=0 := by
    obtain ⟨i0,bi,gi⟩ := (cyclic_internal_null_weights_zero i).mp az
    have axis := actual_minimum_cyclic_internal_null_axis strict ho f6 nonaligned
      noEigen escape H i0 bi gi
    have e4 : coordinate (K:=K) i∈zeroSpace A 4 := by
      rw [F4]
      exact (show U≤U⊔K∙w from le_sup_left) axis
    have adj := vanish5 j off wz (mat_zeroSpace ho 4 (by decide) e4)
    change row (A j) (coordinate (K:=K) i)=0 at adj
    rwa [row_coordinate] at adj
  have qvan (i : Fin 18) (off : a i≠0) : monomialStageDefect A 1 i=0 :=
    vanishU i off (F3 (zeroSpace_mono A (by decide : 2≤3) (monomialStageDefect_mem A 1)))
  have headBefore (i : Fin 18) (i0 : i≠0) (off : a i≠0) (wNZ : w i≠0) :
      firstSeed A b i≠0 := by
    intro gi
    have bi : b i≠0 := fun z=>off ((cyclic_internal_null_weights_zero i).mpr ⟨i0,z,gi⟩)
    have hw : w∈zeroSpace A 5 := zeroSpace_mono A (by decide : 4≤5) wIn4
    have g : diag b w∈annih (treeSpace A 6) :=
      paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem hw)
    have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
    have flags := (actual_minimum_nonaligned_cyclic_flags strict ho f6 nonaligned noEigen escape).1
    rw [←T.measured.backFull,flags 4 (by decide)] at g
    obtain ⟨P,_,hP⟩ := mem_weightedBand.mp g
    have h := congrFun hP i
    simp only [weightedEval_apply,diag_apply,gi,mul_zero] at h
    exact wNZ ((mul_eq_zero.mp h.symm).resolve_left bi)
  have h3 : w 3≠0 := by
    intro w3
    apply no_later_row_with_only_origin_receipt strict ho (i:=3) (by decide)
      (qzero:=qvan 3 a3)
    intro i i0
    by_cases i1 : i=1
    · rw [i1]; exact noCoreTap 3 a3 w3 1 a1
    · by_cases i2 : i=2
      · rw [i2]; exact noCoreTap 3 a3 w3 2 a2
      · apply strict
        change 3 ≤ i.val
        have n0 : i.val≠0 := fun e=>i0 (Fin.ext e)
        have n1 : i.val≠1 := fun e=>i1 (Fin.ext e)
        have n2 : i.val≠2 := fun e=>i2 (Fin.ext e)
        omega
  have h4 : w 4=0 := by
    by_contra h
    let T : Finset (Fin 18) := {3,4}
    apply actual_minimum_cyclic_rank_two_latest_core_before_second strict ho f6 nonaligned
      noEigen escape H k0 bk gk latest T (by decide)
    · intro i hi
      change i∈({3,4}: Finset (Fin 18)) at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (by decide : (3:Fin 18)<4).trans after5
      · exact after5
    · intro i hi
      change i∈({3,4}: Finset (Fin 18)) at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨headBefore 3 (by decide) a3 h3,h3⟩
      · exact ⟨headBefore 4 (by decide) a4 h,h⟩
  have A41 := noCoreTap 4 a4 h4 1 a1
  have A42 := noCoreTap 4 a4 h4 2 a2
  have tail (i : Fin 18) (i0 : i≠0) (i1 : i≠1) (i2 : i≠2) (i3 : i≠3) : (4:Fin 18) ≤ i := by
    change 4 ≤ i.val
    have n0 : i.val≠0 := fun e=>i0 (Fin.ext e)
    have n1 : i.val≠1 := fun e=>i1 (Fin.ext e)
    have n2 : i.val≠2 := fun e=>i2 (Fin.ext e)
    have n3 : i.val≠3 := fun e=>i3 (Fin.ext e)
    omega
  have aw := vanish5 4 a4 h4 (mat_zeroSpace ho 4 (by decide) wIn4)
  have oneTap : mat A w 4=A 4 3*w 3 := by
    change (∑ i : Fin 18,A 4 i*w i)=_
    rw [Finset.sum_eq_single (3:Fin 18)]
    · intro i _ i3
      by_cases i0 : i=0
      · rw [i0,wOrigin,mul_zero]
      · by_cases i1 : i=1
        · rw [i1,A41,zero_mul]
        · by_cases i2 : i=2
          · rw [i2,A42,zero_mul]
          · rw [strict _ _ (tail i i0 i1 i2 i3),zero_mul]
    · simp
  rw [oneTap] at aw
  have A43 : A 4 3=0 := (mul_eq_zero.mp aw).resolve_right h3
  apply no_later_row_with_only_origin_receipt strict ho (i:=4) (by decide)
    (qzero:=qvan 4 a4)
  intro i i0
  by_cases i1 : i=1
  · rw [i1]; exact A41
  · by_cases i2 : i=2
    · rw [i2]; exact A42
    · by_cases i3 : i=3
      · rw [i3]; exact A43
      · exact strict _ _ (tail i i0 i1 i2 i3)

#print axioms actual_minimum_cyclic_rank_two_third_core_four_or_five

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
