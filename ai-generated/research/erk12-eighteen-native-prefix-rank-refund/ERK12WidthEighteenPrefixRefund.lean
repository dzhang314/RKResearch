module
public import ERK12WidthEighteenDeletedAxisLifts
public import RKCert.ReviewedNative.PhysicalRestrictionDual

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpOmittedOriginalRows (Q : SharpPaidRetraction A b) : Finset (Fin 18) :=
  Finset.univ \ Q.kept

theorem mem_sharpOmittedOriginalRows {Q : SharpPaidRetraction A b} {i : Fin 18} :
    i ∈ sharpOmittedOriginalRows Q ↔ i ∉ Q.kept := by
  simp [sharpOmittedOriginalRows]

/-- A literal omitted coordinate contributes one independent
dimension of the original core invisible on the physical prefix. -/
theorem sharp_omission_refund_prefix_rank
    (Q : SharpPaidRetraction A b) {cut : Fin 18}
    (notOrigin : cut≠0) (keepEarly : ∀ i : Fin 18,i < cut → i∈Q.kept) :
    (sharpOmittedOriginalRows Q).card+
      finrank K ((sharpRawAnchoredBalanced A b).map (restrictStageColumns (Finset.Iio cut))) ≤
        finrank K (sharpRawAnchoredBalanced A b) := by
  classical
  let G := sharpRawAnchoredBalanced A b
  let M := sharpOmittedOriginalRows Q
  let R := restrictStageColumns (K:=K) (Finset.Iio cut)
  let U := G ⊓ R.ker
  let observe := (restrictStageColumns (K:=K) M).domRestrict U
  have before (i : M) : cut ≤ i.val := by
    apply le_of_not_gt
    intro early
    exact (mem_sharpOmittedOriginalRows.mp i.property) (keepEarly i.val early)
  have same (i : M) : sharpDeletedAxisLift Q i.val ∈ U := by
    apply Submodule.mem_inf.mpr
    refine ⟨sharp_deleted_axis_lift_invariant_core Q (fun z=>notOrigin
      (le_antisymm (z ▸ before i) (Fin.zero_le _))),?_⟩
    change R (sharpDeletedAxisLift Q i.val)=0
    ext j
    change sharpDeletedAxisLift Q i.val j.val=0
    have early : j.val < cut := Finset.mem_Iio.mp j.property
    exact sharp_deleted_axis_lift_late Q i.val _ (early.trans_le (before i))
  have full : Function.Surjective observe := by
    intro f
    let v : Fin 18 → K := ∑ i : M,f i • sharpDeletedAxisLift Q i.val
    have vU : v ∈ U := U.sum_mem (fun i _=>U.smul_mem (f i) (same i))
    refine ⟨⟨v,vU⟩,?_⟩
    ext j
    change v j.val=f j
    have omitted : j.val ∉ Q.kept := mem_sharpOmittedOriginalRows.mp j.property
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      sharp_deleted_axis_reads_at_omission Q _ omitted]
    rw [Finset.sum_eq_single j]
    · simp [coordinate]
    · intro i _ ne
      have diff : j.val≠i.val := fun eq=>ne (Subtype.ext eq.symm)
      simp [coordinate,diff]
    · simp
  have lower := LinearMap.finrank_le_finrank_of_surjective full
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at lower
  let rp := R.domRestrict G
  have ker : rp.ker=U.comap G.subtype := by
    ext v
    change R (v:Fin 18 → K)=0 ↔ (v:Fin 18 → K) ∈ U
    exact ⟨fun q=>Submodule.mem_inf.mpr ⟨v.property,q⟩,fun inK=>(Submodule.mem_inf.mp inK).2⟩
  have eq := rp.finrank_range_add_finrank_ker
  rw [ker,(Submodule.comapSubtypeEquivOfLe (inf_le_left : U≤G)).finrank_eq] at eq
  change finrank K (R.domRestrict G).range+finrank K U=finrank K G at eq
  rw [LinearMap.range_domRestrict] at eq
  change M.card+finrank K (G.map R)≤finrank K G
  omega

/-- Exact original-prefix clock count for the genuine retained
six-slot geometry: every omission is charged after the cut. -/
theorem sharp_omissions_add_original_prefix
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Q.kept) :
    (sharpOmittedOriginalRows Q).card+cut.val=12 := by
  have holes : (sharpOmittedOriginalRows Q).card+Q.kept.card=18 := by
    have e := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q.kept)
    simpa only [sharpOmittedOriginalRows,Finset.card_univ,Fintype.card_fin] using e
  have early : Q.kept.filter (fun i=>i < cut)=Finset.Iio cut := by
    ext i
    rw [Finset.mem_filter,Finset.mem_Iio]
    exact ⟨And.right,fun lt=>⟨keepEarly _ lt,lt⟩⟩
  have later : (Q.kept.filter (fun i=>¬ i < cut))=retainedAtOrAfter Q.kept cut := by
    ext i
    rw [Finset.mem_filter,mem_retainedAtOrAfter]
    exact and_congr_right' (not_lt)
  have paid := Finset.card_filter_add_card_filter_not (s:=Q.kept) (fun i=>i < cut)
  rw [early,Fin.card_Iio,later,retainedAtOrAfter_card C.kept,C.five] at paid
  omega

#print axioms sharp_omission_refund_prefix_rank
#print axioms sharp_omissions_add_original_prefix

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
