module

public import RKCert.ReviewedNative.Chronological.RationalGuardedChainEndpoints
public import RKCert.ReviewedNative.Chronological.ShiftedChainDenominator

public section

/-! # Uniformly lift a normalized terminal basis to the full chain kernel -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

variable {K ι β : Type*} [Field K] [Fintype β]

/-- The column space of the entrywise translated matrix is the
translate of the original column space. -/
theorem parameterShift_matrix_range (a : K) (U : Matrix ι β (RatFunc K)) :
    LinearMap.range (U.map (parameterShift a)).mulVecLin =
      (LinearMap.range U.mulVecLin).map (parameterShiftVec ι a) := by
  let σ := (parameterShift a).toRingHom
  have act (x : β → RatFunc K) :
      (U.map (parameterShift a)).mulVecLin (parameterShiftVec β a x) =
        parameterShiftVec ι a (U.mulVecLin x) := by
    funext i
    have sx : parameterShiftVec β a x = σ ∘ x := funext fun j => parameterShiftVec_apply a x j
    rw [sx, parameterShiftVec_apply]
    exact (RingHom.map_mulVec σ U x i).symm
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have recover : parameterShiftVec β a (parameterShiftVec β (-a) x) = x := by
      rw [parameterShiftVec_add,add_neg_cancel,parameterShiftVec_zero]
    rw [← recover, act]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  · rintro _ ⟨v,⟨x,rfl⟩,rfl⟩
    exact ⟨parameterShiftVec β a x, act x⟩

/-- Lift a given basis through an equivalence which is a literal
coordinate read. The resulting full basis retains exactly those
coordinates, without making any independent choice of chart. -/
theorem lift_matrix_basis_through_coordinate_read
    {F ξ : Type*} [Field F] [DecidableEq β]
    (E : Submodule F (ξ → F)) (Z : Submodule F (ι → F))
    (rows : ι → ξ) (L : E ≃ₗ[F] Z)
    (literal : ∀ v : E, (L v : ι → F) = fun i => v.val (rows i))
    (U : Matrix ι β F) (rangeU : LinearMap.range U.mulVecLin = Z) :
    ∃ V : Matrix ξ β F, LinearMap.range V.mulVecLin = E ∧ V.submatrix rows id = U := by
  let u := U.mulVecLin.codRestrict Z (fun x => rangeU ▸ LinearMap.mem_range_self _ x)
  let v := E.subtype.comp (L.symm.toLinearMap.comp u)
  let V := v.toMatrix'
  have vread : V.mulVecLin = v := LinearMap.ext fun x => LinearMap.toMatrix'_mulVec v x
  refine ⟨V,?_,?_⟩
  · rw [vread]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (L.symm (u x)).property
    · intro w hw
      have mem : (L ⟨w,hw⟩ : ι → F) ∈ LinearMap.range U.mulVecLin :=
        rangeU.symm ▸ (L ⟨w,hw⟩).property
      obtain ⟨x,hx⟩ := mem
      refine ⟨x, ?_⟩
      have e : u x = L ⟨w,hw⟩ := Subtype.ext hx
      change (L.symm (u x) : ξ → F) = w
      rw [e, L.symm_apply_apply]
  · apply Matrix.toLin'.injective
    change (V.submatrix rows id).mulVecLin = U.mulVecLin
    apply LinearMap.ext
    intro x
    funext i
    change V.mulVecLin x (rows i) = U.mulVecLin x i
    rw [vread]
    have e := congrFun (literal (L.symm (u x))) i
    rw [L.apply_symm_apply] at e
    exact e.symm

/-- The final basis of the full guarded kernel is the entrywise
translated normalized basis, and its final pivots still form the
literal identity. -/
theorem guardedRationalChain_lift_shifted_basis
    {κ η : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] {t : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (R : Submodule (RatFunc K) (ι → RatFunc K))
    (U : Matrix ι β (RatFunc K)) (rangeU : LinearMap.range U.mulVecLin = R)
    (pivot : β ↪ ι) (identity : U.submatrix pivot id = 1) :
    let E := ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap K[X] (RatFunc K))).mulVecLin.ker
    let Z := R.map (parameterShiftVec ι (t:K))
    ∀ (L : E ≃ₗ[RatFunc K] Z),
      (∀ v : E, (L v : ι → RatFunc K) = fun j => v.val (Fin.last t,j)) →
      ∃ V : Matrix (Fin (t+1) × ι) β (RatFunc K),
        LinearMap.range V.mulVecLin = E ∧
        V.submatrix (fun j => (Fin.last t,j)) id = U.map (parameterShift (t:K)) ∧
        V.submatrix (fun j => (Fin.last t,pivot j)) id = 1 := by
  intro E Z L literal
  let U' := U.map (parameterShift (t:K))
  have r : LinearMap.range U'.mulVecLin = Z := by
    change LinearMap.range (U.map (parameterShift (t:K))).mulVecLin =
      R.map (parameterShiftVec ι (t:K))
    rw [parameterShift_matrix_range,rangeU]
  obtain ⟨V,rangeV,proj⟩ :=
    lift_matrix_basis_through_coordinate_read E Z _ L literal U' r
  refine ⟨V,rangeV,proj,?_⟩
  change (V.submatrix (fun j => (Fin.last t,j)) id).submatrix pivot id = 1
  rw [proj]
  change (U.submatrix pivot id).map ((parameterShift (t:K)).toRingHom) = 1
  rw [identity,Matrix.map_one _ (map_zero _) (map_one _)]

end RKResearch.Certified.Graded.Chronological
