module
public import RKCert.ReviewedNative.Chronological.InterleavedPivotThreshold

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- The completed local theorem on any finite ordered index type. -/
theorem ordered_mixed_window_rank_bound {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (x : ι → K) (B : Matrix ι ι K)
    (U : Submodule K (ι → K)) (V : Submodule K (Dual K (ι → K)))
    (hB : B.IsLowerTriangular)
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U)
    (r : ℕ) (hr : finrank K U+finrank K V=r)
    (hchar : ∀ j : ℕ,0<j → j≤r+1 → (j:K)≠0) :
    Fintype.card ι≤(r+2)*(Fintype.card ι-B.rank)+r := by
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  obtain ⟨hb,hu,hv,hU,hV,hQ₁,_⟩ := ordered_reindex_mixed e x B hB U V hBU hBV hQ
  have h := mixed_window_rank_bound _ _ _ _ hb hU hV hQ₁ r (by omega) hchar
  rw [Matrix.rank_reindex] at h
  exact h

/-- For canonical reduced pivot coordinates, ambient readout and
basis insertion give the actual restricted primitive. -/
theorem pivotCompression_mulVecLin (U : Submodule K (Fin n → K))
    (B : Matrix (Fin n) (Fin n) K) :
    (pivotCompression U B).mulVecLin=
      ((LinearMap.funLeft K K Subtype.val).comp B.mulVecLin).comp
        (U.subtype.comp (pivotCoordinates U).symm.toLinearMap) := by
  apply LinearMap.ext
  intro z
  funext i
  change (∑ j : coordinatePivots U,B.mulVecLin (reducedPivotBasis U j).val i.val*z j)=
    B.mulVecLin ((pivotCoordinates U).symm z).val i.val
  have h := (reducedPivotBasis U).sum_repr ((pivotCoordinates U).symm z)
  have he := congrArg (fun v : U => B.mulVecLin v.val i.val) h
  rw [← he]
  simp only [Submodule.coe_sum,map_sum,Finset.sum_apply,Submodule.coe_smul,map_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [reducedPivotBasis,Basis.ofEquivFun_repr_apply,LinearEquiv.apply_symm_apply]
  exact mul_comm _ _

theorem pivotCompression_intertwine (U : Submodule K (Fin n → K))
    (B : Matrix (Fin n) (Fin n) K) (hInv : ∀ z∈U,B.mulVecLin z∈U) :
    let j := U.subtype.comp (pivotCoordinates U).symm.toLinearMap
    B.mulVecLin.comp j=j.comp (pivotCompression U B).mulVecLin := by
  intro j
  apply LinearMap.ext
  intro z
  let v := (pivotCoordinates U).symm z
  have hv : B.mulVecLin v.val ∈ U := hInv _ v.property
  change B.mulVecLin v.val=((pivotCoordinates U).symm ((pivotCompression U B).mulVecLin z)).val
  rw [pivotCompression_mulVecLin]
  change B.mulVecLin v.val=((pivotCoordinates U).symm (fun i=>B.mulVecLin v.val i.val)).val
  have h := (pivotCoordinates U).symm_apply_apply ⟨B.mulVecLin v.val,hv⟩
  exact (congrArg (fun w : U=>w.val) h).symm


theorem reindex_mulVecLin_conjugate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (B : Matrix ι ι K) :
    let E := LinearEquiv.funCongrLeft K K e.symm
    (B.reindex e e).mulVecLin=E.toLinearMap.comp (B.mulVecLin.comp E.symm.toLinearMap) := by
  intro E
  exact Matrix.mulVecLin_reindex e e B

/-- A clock escape dimension, expressed by a quotient-free span. -/
def clockEscapeDimension {E : Type*} [AddCommGroup E] [Module K E]
    (X : E →ₗ[K] E) (W : Submodule K E) : ℕ :=
  finrank K (W⊔W.map X : Submodule K E)-finrank K W

/-- The weak version of the two-elimination window estimate.
The returned kernel is that of the literal compressed primitive on
the image of C/A in its reduced chronological pivot basis. -/
theorem chronological_window_bound
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (A C : Submodule K (Fin n → K))
    (hB : B.IsLowerTriangular) (hAC : A≤C)
    (hBA : ∀ z∈A,B.mulVecLin z∈A) (hBC : ∀ z∈C,B.mulVecLin z∈C)
    (hXA : ∀ z∈A,(diagonal x).mulVecLin z∈C)
    (hQ : ∀ z∈C,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈A)
    (d : ℕ) (hd : clockEscapeDimension (diagonal x).mulVecLin A+
      clockEscapeDimension (diagonal x).mulVecLin C=d)
    (hchar : ∀ j : ℕ,0<j → j≤d+1 → (j:K)≠0) :
    let e := (Fintype.orderIsoFinOfCardEq (keptCoordinates A) rfl).symm
    let E := LinearEquiv.funCongrLeft K K e.symm.toEquiv
    let π := E.toLinearMap.comp (keptRead A)
    let C₁ := C.map π
    let B₁ := (quotientCompression A B).reindex e.toEquiv e.toEquiv
    let B₂ := pivotCompression C₁ B₁
    (finrank K C≤finrank K A+(d+2)*finrank K B₂.mulVecLin.ker+d) ∧
    finrank K B₂.mulVecLin.ker+finrank K (A⊔C.map B.mulVecLin : Submodule K (Fin n → K))=
      finrank K C := by
  intro e E π C₁ B₁ B₂
  let ι := (keptInsert A).comp E.symm.toLinearMap
  let X := (diagonal x).mulVecLin
  let y := fun i=>x (e.symm i).val
  let X₁ := (diagonal y).mulVecLin
  let U₁ := A.map (π.comp X)
  have hker : π.ker=A := by
    have h0 : π.ker=(keptRead A).ker := by
      ext z
      simp only [LinearMap.mem_ker]
      change E (keptRead A z)=0 ↔ keptRead A z=0
      rw [← E.map_zero]
      exact E.injective.eq_iff
    exact h0.trans (keptRead_ker A)
  have hsplit : π.comp ι=LinearMap.id := by
    apply LinearMap.ext
    intro z
    change E (keptRead A (keptInsert A (E.symm z)))=z
    rw [keptRead_insert,E.apply_symm_apply]
  have hb₁ : B₁.mulVecLin=E.toLinearMap.comp
      ((quotientCompression A B).mulVecLin.comp E.symm.toLinearMap) :=
    reindex_mulVecLin_conjugate e.toEquiv (quotientCompression A B)
  have hdesc : π.comp B.mulVecLin=B₁.mulVecLin.comp π := by
    apply LinearMap.ext
    intro z
    rw [hb₁]
    change E (keptRead A (B.mulVecLin z))=
      E ((quotientCompression A B).mulVecLin (E.symm (E (keptRead A z))))
    rw [E.symm_apply_apply]
    exact congrArg E (LinearMap.congr_fun (quotientCompression_intertwine A B hBA) z)
  have hX₁ : (π.comp X).comp ι=X₁ := by
    have he := quotientCompression_mulVecLin A (diagonal x)
    rw [quotientCompression_clock] at he
    have hf := reindex_mulVecLin_conjugate e.toEquiv (diagonal (fun i : keptCoordinates A=>x i.val))
    change ((diagonal (fun i : keptCoordinates A=>x i.val)).reindex e.toEquiv e.toEquiv).mulVecLin=
      E.toLinearMap.comp ((diagonal (fun i : keptCoordinates A=>x i.val)).mulVecLin.comp E.symm.toLinearMap) at hf
    rw [Matrix.reindex_apply,Matrix.submatrix_diagonal_equiv] at hf
    change X₁= _ at hf
    rw [hf,he]
    rfl
  obtain ⟨hU₁,hUinv,hCinv,hQ₁⟩ := quotient_commutator_invariant_spaces X B.mulVecLin A C
    hAC hBA hBC hXA (by
      intro z hz
      change commutatorResidual (diagonal x).mulVecLin B.mulVecLin z∈A
      rw [← matrix_residual_linear]
      exact hQ z hz)
    π ι B₁.mulVecLin hker hsplit hdesc
  rw [hX₁] at hQ₁
  let j := C₁.subtype.comp (pivotCoordinates C₁).symm.toLinearMap
  let ρ := LinearMap.funLeft K K (fun i : coordinatePivots C₁=>i.val)
  let U₂ := U₁.map ρ
  let V₂ := C₁.dualAnnihilator.map ((X₁.comp j).dualMap)
  have hrange : j.range=C₁ := by
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  have hs₂ : ρ.comp j=LinearMap.id := by
    apply LinearMap.ext
    intro z
    change pivotCoordinates C₁ ((pivotCoordinates C₁).symm z)=z
    exact LinearEquiv.apply_symm_apply _ _
  have hb₂ : B₁.mulVecLin.comp j=j.comp B₂.mulVecLin :=
    pivotCompression_intertwine C₁ B₁ hCinv
  obtain ⟨hU₂,hV₂,hQ₂⟩ := restriction_commutator_invariant_spaces X₁ B₁.mulVecLin U₁ C₁
    hU₁ hUinv hQ₁ ρ j B₂.mulVecLin hs₂ hrange hb₂
  let y₂ := fun i : coordinatePivots C₁=>y i.val
  have hX₂ : (ρ.comp X₁).comp j=(diagonal y₂).mulVecLin := by
    have he := pivotCompression_mulVecLin C₁ (diagonal y)
    rw [pivotCompression_clock] at he
    exact he.symm
  rw [hX₂] at hQ₂
  have hbudget := two_elimination_dimension_budget X A C π ι hAC hXA hker hsplit j hrange
  rw [hX₁] at hbudget
  change finrank K U₁+finrank K V₂+finrank K A+finrank K C=
    finrank K (A⊔A.map X : Submodule K (Fin n → K))+
      finrank K (C⊔C.map X : Submodule K (Fin n → K)) at hbudget
  have hA : finrank K A≤finrank K (A⊔A.map X : Submodule K (Fin n → K)) :=
    Submodule.finrank_mono le_sup_left
  have hC : finrank K C≤finrank K (C⊔C.map X : Submodule K (Fin n → K)) :=
    Submodule.finrank_mono le_sup_left
  change clockEscapeDimension X A+clockEscapeDimension X C=d at hd
  dsimp [clockEscapeDimension] at hd
  have hUle : finrank K U₂≤finrank K U₁ := Submodule.finrank_map_le _ _
  let r := finrank K U₂+finrank K V₂
  have hr : r≤d := by dsimp [r]; omega
  have hb₁L : B₁.IsLowerTriangular := by
    intro i j hij
    exact quotientCompression_lower A B hB (e.symm.strictMono hij)
  have hb₂L : B₂.IsLowerTriangular := pivotCompression_lower C₁ B₁ hb₁L
  have hfinal := ordered_mixed_window_rank_bound y₂ B₂ U₂ V₂ hb₂L hU₂ hV₂
    (by simpa only [matrix_residual_linear] using hQ₂) r rfl
    (fun j hj hle=>hchar j hj (by omega))
  have hcard : Fintype.card (coordinatePivots C₁)=finrank K C₁ := by
    rw [Fintype.card_coe,pivots_card (coordinateReads C₁) (coordinateReads_separate C₁)]
  have hdim : finrank K C₁+finrank K A=finrank K C :=
    quotient_image_dimension A C π hker hAC
  have hrank : B₂.rank=finrank K B₂.mulVecLin.range := by
    rw [B₂.rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _),
      Matrix.toLin_eq_toLin',Matrix.toLin'_apply']
  have hnull := B₂.mulVecLin.finrank_range_add_finrank_ker
  rw [← hrank,Module.finrank_fintype_fun_eq_card] at hnull
  have hsub : Fintype.card (coordinatePivots C₁)-B₂.rank=finrank K B₂.mulVecLin.ker := by omega
  rw [hsub,hcard] at hfinal
  have hm := Nat.mul_le_mul_right (finrank K B₂.mulVecLin.ker) (show r+2≤d+2 by omega)
  constructor
  · omega
  · have hjinj : Function.Injective j := by
      intro v w he
      have h := congrArg ρ he
      change (ρ.comp j) v=(ρ.comp j) w at h
      rwa [hs₂] at h
    have hjker := LinearMap.ker_eq_bot.mpr hjinj
    have hI : B₂.mulVecLin.range.map j=C₁.map B₁.mulVecLin := by
      rw [← LinearMap.range_comp,← hb₂,LinearMap.range_comp,hrange]
    have hD := quotient_image_dimension ⊥ B₂.mulVecLin.range j hjker bot_le
    rw [hI,finrank_bot,add_zero] at hD
    have hAmap : A.map π=⊥ := by
      apply bot_unique
      rintro _ ⟨z,hz,rfl⟩
      have he : π z=0 := LinearMap.mem_ker.mp (hker.symm ▸ hz)
      rw [he]
      exact Submodule.zero_mem _
    have hmap : (A⊔C.map B.mulVecLin : Submodule K (Fin n → K)).map π=
        C₁.map B₁.mulVecLin := by
      rw [Submodule.map_sup,hAmap,bot_sup_eq,← Submodule.map_comp,hdesc,Submodule.map_comp]
    have hdim' := quotient_image_dimension A (A⊔C.map B.mulVecLin) π hker le_sup_left
    rw [hmap,hD,← hrank] at hdim'
    omega

/-- Intrinsic Proposition 5.4: the quotient kernel dimension is
the difference between the dimension of C and its image modulo A. -/
theorem chronological_window_intrinsic_bound
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (A C : Submodule K (Fin n → K))
    (hB : B.IsLowerTriangular) (hAC : A≤C)
    (hBA : ∀ z∈A,B.mulVecLin z∈A) (hBC : ∀ z∈C,B.mulVecLin z∈C)
    (hXA : ∀ z∈A,(diagonal x).mulVecLin z∈C)
    (hQ : ∀ z∈C,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈A)
    (d : ℕ) (hd : clockEscapeDimension (diagonal x).mulVecLin A+
      clockEscapeDimension (diagonal x).mulVecLin C=d)
    (hchar : ∀ j : ℕ,0<j → j≤d+1 → (j:K)≠0) :
    finrank K C≤finrank K A+(d+2)*(finrank K C-
      finrank K (A⊔C.map B.mulVecLin : Submodule K (Fin n → K)))+d := by
  obtain ⟨h,hk⟩ := chronological_window_bound x B A C hB hAC hBA hBC hXA hQ d hd hchar
  have he := Nat.eq_sub_of_add_eq hk
  rwa [he] at h

end
end RKResearch.Certified.Graded.Chronological
