module

public import RKCert.ReviewedNative.Chronological.Pivots
public import RKCert.ReviewedNative.Chronological.TriangularPrimary

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

def coordinateReads (U : Submodule K (Fin s → K)) : Fin s → Module.Dual K U :=
  fun i => (LinearMap.proj i).comp U.subtype

@[simp] theorem coordinateReads_apply (U : Submodule K (Fin s → K)) (i : Fin s) (v : U) :
    coordinateReads U i v = v.val i := rfl

theorem coordinateReads_separate (U : Submodule K (Fin s → K)) (v : U)
    (h : ∀ i, coordinateReads U i v=0) : v=0 := by
  apply Subtype.ext
  funext i
  exact h i

abbrev coordinatePivots (U : Submodule K (Fin s → K)) :=
  pivots (K := K) (coordinateReads U)

def pivotCoordinates (U : Submodule K (Fin s → K)) :
    U ≃ₗ[K] (coordinatePivots U → K) :=
  evalAtPivotsEquiv (coordinateReads U) (coordinateReads_separate U)

@[simp] theorem pivotCoordinates_apply (U : Submodule K (Fin s → K)) (v : U)
    (i : coordinatePivots U) : pivotCoordinates U v i=v.val i.val := rfl

/-- The canonical reduced first-pivot basis for a subspace of
chronologically ordered coordinate vectors. -/
def reducedPivotBasis (U : Submodule K (Fin s → K)) : Basis (coordinatePivots U) K U :=
  Basis.ofEquivFun (pivotCoordinates U)

theorem reducedPivotBasis_read (U : Submodule K (Fin s → K)) (i j : coordinatePivots U) :
    (reducedPivotBasis U j).val i.val = if j=i then 1 else 0 := by
  rw [← pivotCoordinates_apply U (reducedPivotBasis U j) i,
    ← Basis.ofEquivFun_repr_apply, ← reducedPivotBasis, Basis.repr_self,
    Finsupp.single_apply] <;> simp [eq_comm]

/-- Vanishing at the earlier greedy pivots implies literal
prefix vanishing for vectors in the subspace. -/
theorem coordinate_prefix_zero_of_pivot_zero (U : Submodule K (Fin s → K))
    (w : U) (j : Fin s) (hw : ∀ k : coordinatePivots U, k.val < j → w.val k.val=0)
    (i : Fin s) (hij : i<j) : w.val i=0 := by
  let Z := (Module.Dual.eval K U w).ker
  have hmem : coordinateReads U i ∈ earlier (K := K) (coordinateReads U) j :=
    Submodule.subset_span ⟨i,hij,rfl⟩
  rw [earlier_eq_pivot_span] at hmem
  have hle : Submodule.span K (coordinateReads U ''
      {l | l ∈ coordinatePivots U ∧ l < j}) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,⟨hl,hlj⟩,rfl⟩
    exact hw ⟨l,hl⟩ hlj
  exact hle hmem

/-- Every basis vector has a literal zero prefix, not merely zeros
on earlier pivot coordinates. -/
theorem reducedPivotBasis_prefix_zero (U : Submodule K (Fin s → K))
    (j : coordinatePivots U) (i : Fin s) (hij : i<j.val) :
    (reducedPivotBasis U j).val i=0 := by
  refine coordinate_prefix_zero_of_pivot_zero U (reducedPivotBasis U j) j.val ?_ i hij
  intro k hkj
  have hne : j≠k := by
    intro he
    exact (ne_of_lt hkj) (congrArg Subtype.val he.symm)
  simp [reducedPivotBasis_read,hne]

/-- Physical-coordinate compression on the reduced pivot basis. -/
def pivotCompression (U : Submodule K (Fin s → K)) (B : Matrix (Fin s) (Fin s) K) :
    Matrix (coordinatePivots U) (coordinatePivots U) K :=
  fun i j => (B *ᵥ (reducedPivotBasis U j).val) i.val

theorem pivotCompression_lower (U : Submodule K (Fin s → K))
    (B : Matrix (Fin s) (Fin s) K) (hB : B.IsLowerTriangular) :
    (pivotCompression U B).IsLowerTriangular := by
  intro i j hij
  change i.val < j.val at hij
  unfold pivotCompression
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ≤ i.val
  · rw [reducedPivotBasis_prefix_zero U j k (hk.trans_lt hij),mul_zero]
  · rw [hB (lt_of_not_ge hk),zero_mul]

theorem pivotCompression_diag (U : Submodule K (Fin s → K))
    (B : Matrix (Fin s) (Fin s) K) (hB : B.IsLowerTriangular)
    (i : coordinatePivots U) :
    pivotCompression U B i i = B i.val i.val := by
  unfold pivotCompression
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single i.val]
  · simp [reducedPivotBasis_read]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hl
    · rw [reducedPivotBasis_prefix_zero U i k hl,mul_zero]
    · rw [hB hl,zero_mul]
  · simp

theorem pivotCompression_clock (U : Submodule K (Fin s → K)) (x : Fin s → K) :
    pivotCompression U (Matrix.diagonal x) = Matrix.diagonal (fun i => x i.val) := by
  ext i j
  unfold pivotCompression
  rw [Matrix.mulVec_diagonal,reducedPivotBasis_read,Matrix.diagonal_apply]
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

/-- For an invariant subspace, the physical-coordinate compression
is exactly the matrix of the restricted endomorphism in its reduced
pivot basis. In particular polynomial expressions commute with this
restriction. -/
theorem pivotCompression_eq_toMatrix (U : Submodule K (Fin s → K))
    (B : Matrix (Fin s) (Fin s) K)
    (hInv : ∀ v ∈ U, B.mulVecLin v ∈ U) :
    pivotCompression U B =
      LinearMap.toMatrix (reducedPivotBasis U) (reducedPivotBasis U)
        (B.mulVecLin.restrict hInv) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change pivotCompression U B i j =
    (Basis.ofEquivFun (pivotCoordinates U)).repr
      (B.mulVecLin.restrict hInv (reducedPivotBasis U j)) i
  rw [Basis.ofEquivFun_repr_apply,pivotCoordinates_apply,LinearMap.coe_restrict_apply]
  rfl

/-- Pivot coordinates extend linearly from the subspace to the whole
ambient coordinate space. -/
def ambientPivotRead (U : Submodule K (Fin s → K)) :
    (Fin s → K) →ₗ[K] (coordinatePivots U → K) :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

def pivotLift (U : Submodule K (Fin s → K)) :
    (Fin s → K) →ₗ[K] U :=
  (pivotCoordinates U).symm.toLinearMap.comp (ambientPivotRead U)

@[simp] theorem pivotLift_read (U : Submodule K (Fin s → K))
    (v : Fin s → K) (i : coordinatePivots U) :
    (pivotLift U v).val i.val = v i.val := by
  rw [← pivotCoordinates_apply U (pivotLift U v) i]
  change pivotCoordinates U ((pivotCoordinates U).symm (ambientPivotRead U v)) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem pivotLift_retract (U : Submodule K (Fin s → K)) (u : U) :
    pivotLift U u.val=u := by
  apply (pivotCoordinates U).injective
  funext i
  simp

theorem pivotLift_zero_of_pivot_zero (U : Submodule K (Fin s → K)) (v : Fin s → K)
    (hv : ∀ j : coordinatePivots U, v j.val=0) : pivotLift U v=0 := by
  apply (pivotCoordinates U).injective
  funext i
  simp [hv]

/-- Projection onto the chosen reduced basis preserves literal
zero prefixes. -/
theorem pivotLift_prefix_zero (U : Submodule K (Fin s → K))
    (v : Fin s → K) (j : Fin s) (hv : ∀ k<j, v k=0)
    (i : Fin s) (hij : i<j) : (pivotLift U v).val i=0 := by
  refine coordinate_prefix_zero_of_pivot_zero U (pivotLift U v) j ?_ i hij
  intro k hkj
  rw [pivotLift_read]
  exact hv k.val hkj

abbrev keptCoordinates (U : Submodule K (Fin s → K)) :=
  {i : Fin s // i ∉ coordinatePivots U}

def pivotResidual (U : Submodule K (Fin s → K)) :
    (Fin s → K) →ₗ[K] (Fin s → K) :=
  LinearMap.id - U.subtype.comp (pivotLift U)

@[simp] theorem pivotResidual_apply (U : Submodule K (Fin s → K))
    (v : Fin s → K) (i : Fin s) :
    pivotResidual U v i=v i-(pivotLift U v).val i := rfl

def keptRead (U : Submodule K (Fin s → K)) :
    (Fin s → K) →ₗ[K] (keptCoordinates U → K) :=
  LinearMap.pi (fun i => (LinearMap.proj i.val).comp (pivotResidual U))

@[simp] theorem keptRead_apply (U : Submodule K (Fin s → K))
    (v : Fin s → K) (i : keptCoordinates U) :
    keptRead U v i=v i.val-(pivotLift U v).val i.val := rfl

def keptInsert (U : Submodule K (Fin s → K)) :
    (keptCoordinates U → K) →ₗ[K] (Fin s → K) where
  toFun v i := if h : i ∉ coordinatePivots U then v ⟨i,h⟩ else 0
  map_add' v w := by
    funext i
    by_cases h : i ∈ coordinatePivots U <;> simp [h]
  map_smul' a v := by
    funext i
    by_cases h : i ∈ coordinatePivots U <;> simp [h]

@[simp] theorem keptInsert_pivot (U : Submodule K (Fin s → K))
    (v : keptCoordinates U → K) (i : coordinatePivots U) :
    keptInsert U v i.val=0 := by
  change (if h : i.val ∉ coordinatePivots U then v ⟨i.val,h⟩ else 0)=0
  simp [i.property]

@[simp] theorem keptInsert_kept (U : Submodule K (Fin s → K))
    (v : keptCoordinates U → K) (i : keptCoordinates U) :
    keptInsert U v i.val=v i := by
  change (if h : i.val ∉ coordinatePivots U then v ⟨i.val,h⟩ else 0)=v i
  simp [i.property]

@[simp] theorem keptRead_insert (U : Submodule K (Fin s → K))
    (v : keptCoordinates U → K) : keptRead U (keptInsert U v)=v := by
  have hz := pivotLift_zero_of_pivot_zero U (keptInsert U v)
    (fun i => keptInsert_pivot U v i)
  funext i
  simp [hz]

theorem keptRead_ker (U : Submodule K (Fin s → K)) : (keptRead U).ker=U := by
  apply le_antisymm
  · intro v hv
    have h0 : keptRead U v=0 := LinearMap.mem_ker.mp hv
    have he : v=(pivotLift U v).val := by
      funext i
      by_cases hi : i∈coordinatePivots U
      · exact (pivotLift_read U v ⟨i,hi⟩).symm
      · have hz := congrFun h0 ⟨i,hi⟩
        exact sub_eq_zero.mp hz
    rw [he]
    exact (pivotLift U v).property
  · intro v hv
    apply LinearMap.mem_ker.mpr
    funext i
    have he := pivotLift_retract U ⟨v,hv⟩
    change pivotLift U v=⟨v,hv⟩ at he
    simp [he]

/-- The quotient by a pivot subspace is identified with its actual
nonpivot coordinates (rather than an arbitrary quotient basis). -/
def keptQuotientEquiv (U : Submodule K (Fin s → K)) :
    ((Fin s → K) ⧸ U) ≃ₗ[K] (keptCoordinates U → K) := by
  let F := U.liftQ (keptRead U) (keptRead_ker U).ge
  have hi : Function.Injective F :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot U (keptRead U)
      (keptRead_ker U).ge (keptRead_ker U).le)
  have hs : Function.Surjective F := fun v => ⟨U.mkQ (keptInsert U v),keptRead_insert U v⟩
  exact LinearEquiv.ofBijective F ⟨hi,hs⟩

@[simp] theorem keptQuotientEquiv_read (U : Submodule K (Fin s → K))
    (v : Fin s → K) : keptQuotientEquiv U (U.mkQ v)=keptRead U v := rfl

theorem keptInsert_single (U : Submodule K (Fin s → K)) (j : keptCoordinates U) :
    keptInsert U (Pi.single j (1:K)) = Pi.single j.val 1 := by
  funext k
  by_cases h : k=j.val
  · subst k
    rw [keptInsert_kept]
    simp
  · by_cases hk : k∈coordinatePivots U
    · rw [keptInsert_pivot U _ ⟨k,hk⟩]
      simp [h]
    · let i : keptCoordinates U := ⟨k,hk⟩
      have hne : i≠j := fun he => h (congrArg Subtype.val he)
      change keptInsert U (Pi.single j 1) i.val = (Pi.single j.val (1:K) : Fin s → K) i.val
      rw [keptInsert_kept]
      change (Pi.single j (1:K) : keptCoordinates U → K) i = (Pi.single j.val (1:K) : Fin s → K) k
      simp [hne,h]

/-- Physical-coordinate quotient compression defined by reading the
actual columns on the retained coordinates. -/
def quotientCompression (U : Submodule K (Fin s → K)) (B : Matrix (Fin s) (Fin s) K) :
    Matrix (keptCoordinates U) (keptCoordinates U) K :=
  fun i j => keptRead U (B.col j.val) i

theorem quotientCompression_lower (U : Submodule K (Fin s → K))
    (B : Matrix (Fin s) (Fin s) K) (hB : B.IsLowerTriangular) :
    (quotientCompression U B).IsLowerTriangular := by
  intro i j hij
  change i.val<j.val at hij
  unfold quotientCompression
  rw [keptRead_apply,pivotLift_prefix_zero U (B.col j.val) j.val
    (fun k hk => hB hk) i.val hij]
  exact sub_eq_zero.mpr (hB hij)

theorem quotientCompression_clock (U : Submodule K (Fin s → K)) (x : Fin s → K) :
    quotientCompression U (Matrix.diagonal x)=Matrix.diagonal (fun i => x i.val) := by
  ext i j
  have hz : ∀ k : coordinatePivots U, (Matrix.diagonal x).col j.val k.val=0 := by
    intro k
    have hne : k.val≠j.val := fun he => j.property (he ▸ k.property)
    simp [Matrix.col,hne]
  unfold quotientCompression
  rw [keptRead_apply,pivotLift_zero_of_pivot_zero U _ hz]
  simp only [Submodule.coe_zero,Pi.zero_apply,sub_zero,Matrix.col,Matrix.diagonal_apply]
  by_cases he : i=j
  · subst j; simp
  · have hne : i.val≠j.val := fun h => he (Subtype.ext h)
    simp [he,hne]

def keptQuotientBasis (U : Submodule K (Fin s → K)) :
    Basis (keptCoordinates U) K ((Fin s → K) ⧸ U) :=
  Basis.ofEquivFun (keptQuotientEquiv U)

theorem keptQuotientBasis_apply (U : Submodule K (Fin s → K)) (j : keptCoordinates U) :
    keptQuotientBasis U j=U.mkQ (Pi.single j.val 1) := by
  apply (keptQuotientEquiv U).injective
  rw [keptQuotientBasis,Basis.coe_ofEquivFun,LinearEquiv.apply_symm_apply,
    keptQuotientEquiv_read,← keptInsert_single U j,keptRead_insert]

/-- The physical-coordinate quotient matrix is the matrix of the
actual map on the quotient whenever B preserves U. -/
theorem quotientCompression_eq_toMatrix (U : Submodule K (Fin s → K))
    (B : Matrix (Fin s) (Fin s) K)
    (hInv : U≤U.comap B.mulVecLin) :
    quotientCompression U B =
      LinearMap.toMatrix (keptQuotientBasis U) (keptQuotientBasis U)
        (U.mapQ U B.mulVecLin hInv) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change quotientCompression U B i j =
    (Basis.ofEquivFun (keptQuotientEquiv U)).repr
      (U.mapQ U B.mulVecLin hInv (keptQuotientBasis U j)) i
  rw [Basis.ofEquivFun_repr_apply,keptQuotientBasis_apply]
  change quotientCompression U B i j =
    keptQuotientEquiv U (U.mkQ (B.mulVecLin (Pi.single j.val 1))) i
  rw [keptQuotientEquiv_read,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

end
end RKResearch.Certified.Graded.Chronological
