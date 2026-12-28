module

public import RKCert.ReviewedNative.Chronological.QuotientCommutator

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open Module

/-- A linear map whose residual on the common kernel of the row
space lands in the column space has rank at most their two dimensions. -/
theorem residual_rank_le_two_spaces {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    (Q : E →ₗ[K] E) (U : Submodule K E) (V : Submodule K (Module.Dual K E))
    (hQ : ∀ z∈V.dualCoannihilator, Q z∈U) :
    finrank K Q.range ≤ finrank K U+finrank K V := by
  let T := U.mkQ.comp Q
  have hker : V.dualCoannihilator ≤ T.ker := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    change U.mkQ (Q z)=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hQ z hz
  have ht := T.finrank_range_add_finrank_ker
  have hv := Subspace.finrank_add_finrank_dualCoannihilator_eq V
  have hk := Submodule.finrank_mono hker
  have hr : finrank K T.range ≤ finrank K V := by omega
  let W := U ⊔ Q.range
  have hW := quotient_image_dimension U W U.mkQ U.ker_mkQ le_sup_left
  have hbot : U.map U.mkQ=⊥ := by
    apply bot_unique
    rintro _ ⟨z,hz,rfl⟩
    simpa using hz
  have he : W.map U.mkQ=T.range := by
    dsimp [W,T]
    rw [Submodule.map_sup,hbot,bot_sup_eq,LinearMap.range_comp]
  rw [he] at hW
  have hQW := Submodule.finrank_mono (show Q.range≤W from le_sup_right)
  omega

open Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- The contribution obtained by projecting each column onto U along
the canonical first-pivot coordinates. -/
def pivotColumnPart (U : Submodule K (Fin s → K)) (Q : Matrix (Fin s) (Fin s) K) :
    Matrix (Fin s) (Fin s) K :=
  ∑ i : coordinatePivots U, vecMulVec (reducedPivotBasis U i).val (Q.row i.val)

theorem pivotColumnPart_apply (U : Submodule K (Fin s → K))
    (Q : Matrix (Fin s) (Fin s) K) (i j : Fin s) :
    pivotColumnPart U Q i j = (pivotLift U (Q.col j)).val i := by
  have h := (reducedPivotBasis U).sum_repr (pivotLift U (Q.col j))
  have he := congrArg (fun z : U => z.val i) h
  rw [← he]
  simp only [pivotColumnPart, Matrix.sum_apply, vecMulVec_apply, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [reducedPivotBasis, Basis.ofEquivFun_repr_apply, pivotCoordinates_apply, pivotLift_read]
  exact mul_comm _ _

theorem pivotColumnPart_lower (U : Submodule K (Fin s → K))
    (Q : Matrix (Fin s) (Fin s) K) (hQ : Q.IsLowerTriangular) :
    (pivotColumnPart U Q).IsLowerTriangular := by
  intro i j hij
  rw [pivotColumnPart_apply]
  exact pivotLift_prefix_zero U (Q.col j) j (fun k hk => hQ hk) i hij

theorem pivotColumnPart_diag (U : Submodule K (Fin s → K))
    (Q : Matrix (Fin s) (Fin s) K) (hQ : Q.IsLowerTriangular) (i : Fin s) :
    pivotColumnPart U Q i i = if i∈coordinatePivots U then Q i i else 0 := by
  rw [pivotColumnPart_apply]
  split_ifs with hi
  · exact pivotLift_read U (Q.col i) ⟨i,hi⟩
  · let w := pivotLift U (Q.col i)
    -- All pivot reads at or before i vanish.
    have hmem : coordinateReads U i ∈ earlier (K := K) (coordinateReads U) (i) := by
      -- nonpivot means the coordinate is dependent on earlier coordinates
      by_contra hn
      exact hi (by simpa [coordinatePivots, pivots] using hn)
    let Z := (Module.Dual.eval K U w).ker
    rw [earlier_eq_pivot_span] at hmem
    have hle : Submodule.span K (coordinateReads U ''
        {l | l ∈ coordinatePivots U ∧ l < i}) ≤ Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,⟨hl,hli⟩,rfl⟩
      change w.val l=0
      exact (pivotLift_read U (Q.col i) ⟨l,hl⟩).trans (hQ hli)
    exact hle hmem

theorem pivotColumnPart_mulVec (U : Submodule K (Fin s → K))
    (Q : Matrix (Fin s) (Fin s) K) (v : Fin s → K) :
    (pivotColumnPart U Q).mulVecLin v = (pivotLift U (Q.mulVecLin v)).val := by
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, pivotColumnPart_apply]
  change (∑ j, (pivotLift U (Q.col j)).val i * v j) =
    (pivotLift U (fun i => ∑ j, Q i j * v j)).val i
  have h : (fun i => ∑ j, Q i j * v j) = ∑ j, v j • Q.col j := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [h, map_sum, Submodule.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Each residual row is in V after removal of the canonical column
contribution. This proves row-space membership without a choice of basis. -/
theorem pivotResidual_rows_mem (U : Submodule K (Fin s → K))
    (V : Submodule K (Module.Dual K (Fin s → K)))
    (Q : Matrix (Fin s) (Fin s) K)
    (hQ : ∀ z∈V.dualCoannihilator, Q.mulVecLin z∈U) (i : Fin s) :
    (LinearMap.proj i).comp ((Q-pivotColumnPart U Q).mulVecLin) ∈ V := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=V),
    Submodule.mem_dualAnnihilator]
  intro z hz
  change ((Q-pivotColumnPart U Q).mulVecLin z) i=0
  have h := pivotColumnPart_mulVec U Q z
  have hr : pivotLift U (Q.mulVecLin z) = ⟨Q.mulVecLin z,hQ z hz⟩ :=
    pivotLift_retract U ⟨Q.mulVecLin z,hQ z hz⟩
  rw [hr] at h
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
  change (Q.mulVecLin z - (pivotColumnPart U Q).mulVecLin z) i=0
  rw [h,sub_self]
  rfl

/-- Row functionals read in reverse chronology, for the canonical
last-pivot basis. -/
def reverseRowReads (V : Submodule K (Module.Dual K (Fin s → K))) :
    Fin s → Module.Dual K V := fun i =>
  (Module.Dual.eval K (Fin s → K) (Pi.single i.rev 1)).comp V.subtype

@[simp] theorem reverseRowReads_apply (V : Submodule K (Module.Dual K (Fin s → K)))
    (i : Fin s) (v : V) :
    reverseRowReads V i v = v.val (Pi.single i.rev 1) := rfl

theorem reverseRowReads_separate (V : Submodule K (Module.Dual K (Fin s → K)))
    (v : V) (h : ∀ i, reverseRowReads V i v=0) : v=0 := by
  apply Subtype.ext
  apply (Pi.basisFun K (Fin s)).ext
  intro i
  rw [Pi.basisFun_apply]
  simpa using h i.rev

abbrev reverseRowPivots (V : Submodule K (Module.Dual K (Fin s → K))) :=
  pivots (K := K) (reverseRowReads V)

def reverseRowCoordinates (V : Submodule K (Module.Dual K (Fin s → K))) :
    V ≃ₗ[K] (reverseRowPivots V → K) :=
  by
  exact @evalAtPivotsEquiv K ↥V _ V.addCommGroup V.module s (FiniteDimensional.finiteDimensional_submodule V) (reverseRowReads V) (reverseRowReads_separate V)

def reverseRowBasis (V : Submodule K (Module.Dual K (Fin s → K))) :
    Basis (reverseRowPivots V) K V := Basis.ofEquivFun (reverseRowCoordinates V)

@[simp] theorem reverseRowCoordinates_apply
    (V : Submodule K (Module.Dual K (Fin s → K))) (v : V)
    (i : reverseRowPivots V) :
    reverseRowCoordinates V v i=v.val (Pi.single i.val.rev 1) := rfl

theorem reverseRowBasis_read (V : Submodule K (Module.Dual K (Fin s → K)))
    (i j : reverseRowPivots V) :
    (reverseRowBasis V j).val (Pi.single i.val.rev 1) = if j=i then 1 else 0 := by
  rw [← reverseRowCoordinates_apply V (reverseRowBasis V j) i,
    ← Basis.ofEquivFun_repr_apply, ← reverseRowBasis, Basis.repr_self,
    Finsupp.single_apply] <;> simp [eq_comm]

theorem reverseRowBasis_suffix_zero (V : Submodule K (Module.Dual K (Fin s → K)))
    (j : reverseRowPivots V) (i : Fin s) (hij : j.val.rev < i) :
    (reverseRowBasis V j).val (Pi.single i 1)=0 := by
  let w := reverseRowBasis V j
  let Z := (Module.Dual.eval K V w).ker
  have hi : i.rev < j.val := by
    simpa only [Fin.rev_rev] using (Fin.rev_lt_rev.mpr hij)
  have hmem : reverseRowReads V i.rev ∈ earlier (K := K) (reverseRowReads V) j.val :=
    Submodule.subset_span ⟨i.rev,hi,rfl⟩
  rw [earlier_eq_pivot_span] at hmem
  have hle : Submodule.span K (reverseRowReads V ''
      {l | l ∈ reverseRowPivots V ∧ l < j.val}) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,⟨hl,hlj⟩,rfl⟩
    change w.val (Pi.single l.rev 1)=0
    have hn : j ≠ ⟨l,hl⟩ := by
      intro he
      exact (ne_of_lt hlj) (congrArg Subtype.val he.symm)
    change (reverseRowBasis V j).val (Pi.single (⟨l,hl⟩ : reverseRowPivots V).val.rev 1)=0
    rw [reverseRowBasis_read]
    simp [hn]
  have hz := hle hmem
  change w.val (Pi.single i.rev.rev 1)=0 at hz
  simpa [w] using hz

/-- The residual after removing the U-columns is a sum of actual
columns at the reverse V-pivots times the reduced V-rows.
The lower triangular support is retained term by term. -/
theorem pivotResidual_decomposition
    (U : Submodule K (Fin s → K)) (V : Submodule K (Module.Dual K (Fin s → K)))
    (Q : Matrix (Fin s) (Fin s) K)
    (hQ : ∀ z∈V.dualCoannihilator, Q.mulVecLin z∈U) :
    let T := Q-pivotColumnPart U Q
    Q = pivotColumnPart U Q +
      ∑ j : reverseRowPivots V,
        vecMulVec (T.col j.val.rev) (fun i => (reverseRowBasis V j).val (Pi.single i 1)) := by
  intro T
  have he : T = ∑ j : reverseRowPivots V,
        vecMulVec (T.col j.val.rev) (fun i => (reverseRowBasis V j).val (Pi.single i 1)) := by
    ext i k
    let w : V := ⟨(LinearMap.proj i).comp T.mulVecLin,pivotResidual_rows_mem U V Q hQ i⟩
    have hs := (reverseRowBasis V).sum_repr w
    have hx := congrArg (fun z : V => z.val (Pi.single k 1)) hs
    have hw (l : Fin s) : w.val (Pi.single l 1)=T i l := by
      change (T *ᵥ Pi.single l 1) i=T i l
      rw [Matrix.mulVec_single]
      simp
    rw [hw] at hx
    rw [← hx]
    simp only [Matrix.sum_apply,vecMulVec_apply,Submodule.coe_sum, LinearMap.sum_apply,
      Submodule.coe_smul,LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [reverseRowBasis,Basis.ofEquivFun_repr_apply,reverseRowCoordinates_apply,hw]
    rfl
  rw [← he]
  dsimp [T]
  abel

/-- At a zero diagonal entry of the residual, every column part has
zero diagonal contribution, and so does the reverse-row remainder. -/
theorem pivotResidual_diag_zero
    (U : Submodule K (Fin s → K)) (Q : Matrix (Fin s) (Fin s) K)
    (hQ : Q.IsLowerTriangular) (i : Fin s) (hi : Q i i=0) :
    (Q-pivotColumnPart U Q) i i=0 := by
  rw [Matrix.sub_apply,pivotColumnPart_diag U Q hQ,hi]
  split_ifs <;> simp

/-- Literal support of the first-pivot row in a lower triangular
residual, including its boundary when the original diagonal vanishes. -/
theorem pivotColumnPart_row_support
    (U : Submodule K (Fin s → K)) (Q : Matrix (Fin s) (Fin s) K)
    (hQ : Q.IsLowerTriangular) (i : coordinatePivots U) (j : Fin s)
    (h : i.val<j ∨ (i.val=j ∧ Q i.val i.val=0)) :
    Q.row i.val j=0 := by
  rcases h with h|⟨rfl,h⟩
  · exact hQ h
  · exact h

/-- Literal support of the reverse-pivot column in the remainder;
the boundary also vanishes if the original diagonal vanishes. -/
theorem pivotResidual_column_support
    (U : Submodule K (Fin s → K)) (Q : Matrix (Fin s) (Fin s) K)
    (hQ : Q.IsLowerTriangular) (j i : Fin s)
    (h : i<j ∨ (i=j ∧ Q j j=0)) :
    (Q-pivotColumnPart U Q).col j i=0 := by
  rcases h with h|⟨rfl,h⟩
  · change Q i j-pivotColumnPart U Q i j=0
    rw [hQ h,pivotColumnPart_lower U Q hQ h,sub_zero]
  · exact pivotResidual_diag_zero U Q hQ _ h

/-- The count of actual rank-one terms equals the two invariant
space dimensions, not the ambient stage count. -/
theorem pivotResidual_term_count (U : Submodule K (Fin s → K))
    (V : Submodule K (Module.Dual K (Fin s → K))) :
    (coordinatePivots U).card+(reverseRowPivots V).card = finrank K U+finrank K V := by
  rw [pivots_card (coordinateReads U) (coordinateReads_separate U)]
  congr 1
  exact @pivots_card K ↥V _ V.addCommGroup V.module s
    (FiniteDimensional.finiteDimensional_submodule V) (reverseRowReads V) (reverseRowReads_separate V)

end
end RKResearch.Certified.Graded.Chronological
