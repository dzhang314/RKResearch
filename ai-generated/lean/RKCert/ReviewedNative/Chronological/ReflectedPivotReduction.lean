module
public import RKCert.ReviewedNative.Chronological.SeparatedPivotReduction
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Fin.Rev

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Reverse the physical stage order and transpose. Negating the clock,
rather than the primitive, preserves the commutator residual. -/
def reflectMatrix (B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Bᵀ.submatrix Fin.rev Fin.rev

theorem reflectMatrix_apply (B : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    reflectMatrix B i j = B j.rev i.rev := rfl

theorem reflectMatrix_involutive (B : Matrix (Fin n) (Fin n) K) :
    reflectMatrix (reflectMatrix B)=B := by
  ext i j; simp [reflectMatrix_apply]

theorem reflectMatrix_mul (A B : Matrix (Fin n) (Fin n) K) :
    reflectMatrix (A*B)=reflectMatrix B*reflectMatrix A := by
  unfold reflectMatrix
  rw [Matrix.transpose_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ Fin.revPerm _).symm

theorem reflectMatrix_pow (B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    reflectMatrix (B^k)=(reflectMatrix B)^k := by
  induction k with
  | zero => simp [reflectMatrix, show (Fin.rev : Fin n → Fin n)=Fin.revPerm from rfl]
  | succ k ih => rw [pow_succ',reflectMatrix_mul,ih,pow_succ]

theorem reflectMatrix_lower (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular) :
    (reflectMatrix B).IsLowerTriangular := by
  intro i j hij
  exact hB (Fin.rev_lt_rev.mpr hij)

theorem reflectMatrix_sub (A B : Matrix (Fin n) (Fin n) K) :
    reflectMatrix (A-B)=reflectMatrix A-reflectMatrix B := by
  rfl

theorem reflectMatrix_diagonal (x : Fin n → K) :
    reflectMatrix (diagonal x)=diagonal (fun i => x i.rev) := by
  ext i j
  simp [reflectMatrix_apply,diagonal_apply]
  split_ifs <;> simp_all

theorem reflectMatrix_residual (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K) :
    reflectMatrix (diagonal x*B-B*diagonal x-B^2)=
    diagonal (fun i => -x i.rev)*reflectMatrix B-
      reflectMatrix B*diagonal (fun i => -x i.rev)-(reflectMatrix B)^2 := by
  rw [reflectMatrix_sub,reflectMatrix_sub,reflectMatrix_mul,reflectMatrix_mul,
    reflectMatrix_diagonal,reflectMatrix_pow]
  have h : diagonal (fun i : Fin n => -x i.rev) = -diagonal (fun i => x i.rev) := by
    ext i j; by_cases hij : i=j <;> simp [diagonal_apply,hij]
  rw [h,neg_mul,mul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg]

theorem reflectMatrix_rank (B : Matrix (Fin n) (Fin n) K) :
    (reflectMatrix B).rank=B.rank := by
  change (Bᵀ.submatrix Fin.revPerm Fin.revPerm).rank=B.rank
  rw [Matrix.rank_submatrix,Matrix.rank_transpose]

/-- Rank equality identifies kernels of comparable powers. -/
theorem matrix_pow_ker_stable_of_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι K) {k m : ℕ} (hkm : k≤m) (hr : (B^m).rank=(B^k).rank) :
    (B^m).mulVecLin.ker=(B^k).mulVecLin.ker := by
  have hle : (B^k).mulVecLin.ker≤(B^m).mulVecLin.ker := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← Nat.sub_add_cancel hkm,pow_add,Matrix.mulVecLin_mul,LinearMap.comp_apply,hz,map_zero]
  have hrank (M : Matrix ι ι K) : M.rank=finrank K M.mulVecLin.range := by
    rw [M.rank_eq_finrank_range_toLin (Pi.basisFun K ι) (Pi.basisFun K ι),
      Matrix.toLin_eq_toLin',Matrix.toLin'_apply']
  have h1 := (B^m).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (B^k).mulVecLin.finrank_range_add_finrank_ker
  rw [hrank,hrank] at hr
  symm
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- The nilpotent-vector threshold is invariant under reverse-transpose. -/
theorem reflectMatrix_threshold (B : Matrix (Fin n) (Fin n) K) (k : ℕ)
    (h : ∀ z, (∃ N : ℕ,((reflectMatrix B)^N).mulVecLin z=0) →
      ((reflectMatrix B)^k).mulVecLin z=0) :
    ∀ z, (∃ N : ℕ,(B^N).mulVecLin z=0) → (B^k).mulVecLin z=0 := by
  intro z ⟨m,hm⟩
  let l := max k m
  have hle (A : Matrix (Fin n) (Fin n) K) {a b : ℕ} (hab : a≤b) :
      (A^a).mulVecLin.ker≤(A^b).mulVecLin.ker := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [← Nat.sub_add_cancel hab,pow_add,Matrix.mulVecLin_mul,LinearMap.comp_apply,hw,map_zero]
  have he : ((reflectMatrix B)^l).mulVecLin.ker=((reflectMatrix B)^k).mulVecLin.ker := by
    apply le_antisymm _ (hle _ (le_max_left _ _))
    intro w hw
    exact LinearMap.mem_ker.mpr (h w ⟨l,LinearMap.mem_ker.mp hw⟩)
  have hrank (M : Matrix (Fin n) (Fin n) K) : M.rank=finrank K M.mulVecLin.range := by
    rw [M.rank_eq_finrank_range_toLin (Pi.basisFun K _) (Pi.basisFun K _),
      Matrix.toLin_eq_toLin',Matrix.toLin'_apply']
  have hr : (B^l).rank=(B^k).rank := by
    rw [← reflectMatrix_rank (B^l),← reflectMatrix_rank (B^k),
      reflectMatrix_pow,reflectMatrix_pow,hrank,hrank]
    have h1 := ((reflectMatrix B)^l).mulVecLin.finrank_range_add_finrank_ker
    have h2 := ((reflectMatrix B)^k).mulVecLin.finrank_range_add_finrank_ker
    rw [he] at h1
    omega
  have hl := hle B (le_max_right k m) (LinearMap.mem_ker.mpr hm)
  rw [matrix_pow_ker_stable_of_rank B (le_max_left k m) hr] at hl
  exact LinearMap.mem_ker.mp hl


/-- The reversed dot-product identification of column vectors and rows. -/
def reflectRow : (Fin n → K) ≃ₗ[K] Dual K (Fin n → K) :=
  (LinearEquiv.funCongrLeft K K Fin.revPerm).trans (dotProductEquiv K (Fin n))

theorem reflectRow_apply (z w : Fin n → K) :
    reflectRow z w = (fun i => z i.rev) ⬝ᵥ w := rfl

theorem reflectRow_symmetric (z w : Fin n → K) :
    reflectRow z w = reflectRow w z := by
  rw [reflectRow_apply,reflectRow_apply,dotProduct,dotProduct]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.revPerm,mul_comm]

theorem reflectRow_intertwine (B : Matrix (Fin n) (Fin n) K) (z : Fin n → K) :
    reflectRow ((reflectMatrix B).mulVecLin z)=B.mulVecLin.dualMap (reflectRow z) := by
  apply LinearMap.ext
  intro w
  rw [reflectRow_apply]
  change (fun i => (reflectMatrix B *ᵥ z) i.rev) ⬝ᵥ w =
    reflectRow z (B *ᵥ w)
  rw [reflectRow_apply]
  have h : (fun i => (reflectMatrix B *ᵥ z) i.rev) = Bᵀ *ᵥ (fun i => z i.rev) := by
    rw [reflectMatrix,show (Fin.rev : Fin n → Fin n)=Fin.revPerm from rfl,
      Matrix.submatrix_mulVec_equiv]
    funext i
    simp [Fin.revPerm]
    rfl
  rw [h,dotProduct_comm,Matrix.dotProduct_transpose_mulVec]

/-- The reflected lower pair has exactly the swapped dimensions,
invariant spaces, and original mixed residual condition. -/
theorem reflectMatrix_mixed (B Q : Matrix (Fin n) (Fin n) K)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (hBU : ∀ z∈U, B.mulVecLin z∈U)
    (hBV : ∀ f∈V, B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,Q.mulVecLin z∈U) :
    let U₁ := V.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap
    let V₁ := U.map (reflectRow (K:=K) (n:=n)).toLinearMap
    finrank K U₁=finrank K V ∧ finrank K V₁=finrank K U ∧
    (∀ z∈U₁,(reflectMatrix B).mulVecLin z∈U₁) ∧
    (∀ f∈V₁,(reflectMatrix B).mulVecLin.dualMap f∈V₁) ∧
    (∀ z∈V₁.dualCoannihilator,(reflectMatrix Q).mulVecLin z∈U₁) := by
  intro U₁ V₁
  refine ⟨LinearEquiv.finrank_map_eq _ _,LinearEquiv.finrank_map_eq _ _,?_,?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    refine ⟨B.mulVecLin.dualMap f,hBV f hf,?_⟩
    apply reflectRow.injective
    rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,reflectRow_intertwine,
      LinearEquiv.apply_symm_apply]
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨B.mulVecLin z,hBU z hz,?_⟩
    rw [LinearEquiv.coe_coe,← reflectRow_intertwine,reflectMatrix_involutive]
  · intro z hz
    have hzu : reflectRow z∈U.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro u hu
      rw [reflectRow_symmetric]
      exact (Submodule.mem_dualCoannihilator z).mp hz _ (Submodule.mem_map_of_mem hu)
    have hv : reflectRow ((reflectMatrix Q).mulVecLin z)∈V := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=V)]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro w hw
      rw [reflectRow_intertwine]
      exact (Submodule.mem_dualAnnihilator _).mp hzu _ (hQ w hw)
    refine ⟨_,hv,?_⟩
    exact reflectRow.symm_apply_apply _


theorem reflectRow_single (z : Fin n → K) (i : Fin n) :
    reflectRow z (Pi.single i.rev 1)=z i := by
  rw [reflectRow_apply,dotProduct_single_one]
  simp

theorem reflectRow_symm_coordinate (f : Dual K (Fin n → K)) (i : Fin n) :
    (reflectRow.symm f) i = f (Pi.single i.rev 1) := by
  rw [← reflectRow_single (reflectRow.symm f) i,LinearEquiv.apply_symm_apply]

/-- Greedy pivot locations are unchanged by an isomorphism of the
space of reads. -/
theorem pivots_equiv {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] (v : Fin n → E) (e : E ≃ₗ[K] F) :
    pivots (K:=K) (fun i => e (v i))=pivots (K:=K) v := by
  apply le_antisymm
  · exact pivots_map_subset v e.toLinearMap
  · have h := pivots_map_subset (fun i => e (v i)) e.symm.toLinearMap
    simpa using h

theorem reflected_column_pivots (V : Submodule K (Dual K (Fin n → K))) :
    coordinatePivots (V.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap)=
      reverseRowPivots V := by
  let e := (reflectRow (K:=K) (n:=n)).symm.submoduleMap V
  let d := e.dualMap
  have he : (fun i => d (coordinateReads _ i))=reverseRowReads V := by
    funext i
    apply LinearMap.ext
    intro f
    change (reflectRow.symm f.val) i=f.val (Pi.single i.rev 1)
    exact reflectRow_symm_coordinate _ _
  exact (pivots_equiv (coordinateReads _) d).symm.trans (congrArg (pivots (K:=K)) he)

theorem reflected_row_pivots (U : Submodule K (Fin n → K)) :
    reverseRowPivots (U.map (reflectRow (K:=K) (n:=n)).toLinearMap)=
      coordinatePivots U := by
  let e := (reflectRow (K:=K) (n:=n)).submoduleMap U
  let d := e.dualMap
  have he : (fun i => d (reverseRowReads _ i))=coordinateReads U := by
    funext i
    apply LinearMap.ext
    intro z
    change reflectRow z.val (Pi.single i.rev 1)=z.val i
    exact reflectRow_single _ _
  exact (pivots_equiv (reverseRowReads _) d).symm.trans (congrArg (pivots (K:=K)) he)


/-- Coordinate relabeling by an order isomorphism preserves triangular
shape, the two mixed spaces, and nilpotent-vector thresholds. -/
theorem ordered_reindex_mixed {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃o κ)
    (x : ι → K) (B : Matrix ι ι K) (hB : B.IsLowerTriangular)
    (U : Submodule K (ι → K)) (V : Submodule K (Dual K (ι → K)))
    (hBU : ∀ z∈U,B.mulVecLin z∈U)
    (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,
      (diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U) :
    let E := LinearEquiv.funCongrLeft K K e.symm.toEquiv
    let b := B.reindex e.toEquiv e.toEquiv
    let X := diagonal (fun i => x (e.symm i))
    let U₁ := U.map E.toLinearMap
    let V₁ := V.map E.symm.dualMap.toLinearMap
    b.IsLowerTriangular ∧ finrank K U₁=finrank K U ∧ finrank K V₁=finrank K V ∧
    (∀ z∈U₁,b.mulVecLin z∈U₁) ∧
    (∀ f∈V₁,b.mulVecLin.dualMap f∈V₁) ∧
    (∀ z∈V₁.dualCoannihilator,(X*b-b*X-b^2).mulVecLin z∈U₁) ∧
    (∀ k : ℕ,(∀ z,(∃ N : ℕ,(b.mulVecLin^N) z=0) → (b.mulVecLin^k) z=0) →
      ∀ z,(∃ N : ℕ,(B.mulVecLin^N) z=0) → (B.mulVecLin^k) z=0) := by
  intro E b X U₁ V₁
  have hbe : E.toLinearMap.comp B.mulVecLin=b.mulVecLin.comp E.toLinearMap := by
    apply LinearMap.ext
    intro z
    change E (B *ᵥ z)=b *ᵥ E z
    rw [show b=B.submatrix e.symm e.symm.toEquiv from rfl,
      Matrix.submatrix_mulVec_equiv B (E z) e.symm e.symm.toEquiv]
    have he : (E z) ∘ e.toEquiv = z := by
      funext i
      change z (e.symm (e i))=z i
      rw [e.symm_apply_apply]
    rw [show e.symm.toEquiv.symm=e.toEquiv from rfl,he]
    rfl
  have hxe : E.toLinearMap.comp (diagonal x).mulVecLin=X.mulVecLin.comp E.toLinearMap := by
    apply LinearMap.ext
    intro z
    funext i
    change ((diagonal x)*ᵥz) (e.symm i) = (X*ᵥE z) i
    simp only [X,Matrix.mulVec_diagonal]
    rfl
  have hsplit : E.toLinearMap.comp E.symm.toLinearMap=LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact E.apply_symm_apply z
  have hker : E.toLinearMap.ker≤V.dualCoannihilator := by
    rw [LinearMap.ker_eq_bot.mpr E.injective]
    exact bot_le
  obtain ⟨hu,hv,hq⟩ := invariant_clock_quotient
    (diagonal x).mulVecLin B.mulVecLin U V hBU hBV
    (by simpa only [← matrix_residual_linear] using hQ)
    E.toLinearMap E.symm.toLinearMap X.mulVecLin b.mulVecLin hker hsplit hxe hbe
  refine ⟨?_,LinearEquiv.finrank_map_eq _ _,LinearEquiv.finrank_map_eq _ _,hu,hv,?_,?_⟩
  · intro i j hij
    exact hB (e.symm.strictMono hij)
  · intro z hz
    rw [matrix_residual_linear]
    exact hq z hz
  · intro k hk z ⟨N,hN⟩
    apply E.injective
    rw [map_zero,show E ((B.mulVecLin^k) z)=(b.mulVecLin^k) (E z) from
      end_pow_intertwine _ _ E.toLinearMap hbe k z]
    apply hk
    refine ⟨N,?_⟩
    change (b.mulVecLin^N) (E.toLinearMap z)=0
    rw [← end_pow_intertwine _ _ E.toLinearMap hbe N z,hN,map_zero]


/-- A strictly smaller mixed budget, with a lift costing at most one
in the nilpotent index. No condition is imposed on the new physical size. -/
def HasMixedReduction (B : Matrix (Fin n) (Fin n) K) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (x : Fin m → K) (b : Matrix (Fin m) (Fin m) K)
    (U : Submodule K (Fin m → K)) (V : Submodule K (Dual K (Fin m → K))),
    b.IsLowerTriangular ∧ finrank K U+finrank K V<r ∧
    (∀ z∈U,b.mulVecLin z∈U) ∧ (∀ f∈V,b.mulVecLin.dualMap f∈V) ∧
    (∀ z∈V.dualCoannihilator,(diagonal x*b-b*diagonal x-b^2).mulVecLin z∈U) ∧
    (∀ k : ℕ,(∀ z,(∃ N : ℕ,(b.mulVecLin^N) z=0) → (b.mulVecLin^k) z=0) →
      ∀ z,(∃ N : ℕ,(B.mulVecLin^N) z=0) → (B.mulVecLin^(k+1)) z=0)

theorem separated_last_pivot_reduce_fin
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (a : coordinatePivots U) (ha : ∀ i : coordinatePivots U, i.val≤a.val)
    (hV : ∀ j : reverseRowPivots V, j.val.rev<a.val)
    (hBU : ∀ z∈U,B.mulVecLin z∈U) (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U) :
    HasMixedReduction B (finrank K U+finrank K V) := by
  let W := clockOrbit (diagonal x).mulVecLin (reducedPivotBasis U a).val
  let b := quotientCompression W B
  let y := fun i : keptCoordinates W => x i.val
  let U₁ := U.map (keptRead W)
  let V₁ := V.map (keptInsert W).dualMap
  have hh := separated_last_pivot_reduce x B hB U V a ha hV hBU hBV hQ
  change b.IsLowerTriangular ∧ finrank K U₁<finrank K U ∧
    finrank K V₁=finrank K V ∧ _ at hh
  obtain ⟨hb,hu,hv,hu₁,hv₁,hq,hlift⟩ := hh
  let e := (Fintype.orderIsoFinOfCardEq (keptCoordinates W) rfl).symm
  have h := ordered_reindex_mixed e y b hb U₁ V₁ hu₁ hv₁ hq
  obtain ⟨hbc,huc,hvc,hU,hV,hQ,hLift⟩ := h
  refine ⟨_,(fun i => y (e.symm i)),_,_,_,hbc,?_,hU,hV,hQ,?_⟩
  · omega
  · intro k hk
    exact hlift k (hLift k hk)

/-- Reflected separated case, including an empty original column
space. The smaller pair is returned on an actual Fin index. -/
theorem separated_first_pivot_reduce_fin
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K) (hB : B.IsLowerTriangular)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (a : reverseRowPivots V) (ha : ∀ i : reverseRowPivots V,i.val≤a.val)
    (hU : ∀ j : coordinatePivots U,a.val.rev<j.val)
    (hBU : ∀ z∈U,B.mulVecLin z∈U) (hBV : ∀ f∈V,B.mulVecLin.dualMap f∈V)
    (hQ : ∀ z∈V.dualCoannihilator,(diagonal x*B-B*diagonal x-B^2).mulVecLin z∈U) :
    HasMixedReduction B (finrank K U+finrank K V) := by
  obtain ⟨hu,hv,hU₁,hV₁,hQ₁⟩ := reflectMatrix_mixed B _ U V hBU hBV hQ
  rw [reflectMatrix_residual] at hQ₁
  let U₁ := V.map (reflectRow (K:=K) (n:=n)).symm.toLinearMap
  let V₁ := U.map (reflectRow (K:=K) (n:=n)).toLinearMap
  have hp : coordinatePivots U₁=reverseRowPivots V := reflected_column_pivots V
  have hq : reverseRowPivots V₁=coordinatePivots U := reflected_row_pivots U
  let a₁ : coordinatePivots U₁ := ⟨a.val,hp.symm ▸ a.property⟩
  have ha₁ (i : coordinatePivots U₁) : i.val≤a₁.val := ha ⟨i.val,hp ▸ i.property⟩
  have hV₂ (j : reverseRowPivots V₁) : j.val.rev<a₁.val := by
    have hh := hU ⟨j.val,hq ▸ j.property⟩
    simpa [a₁] using Fin.rev_lt_rev.mpr hh
  have h := separated_last_pivot_reduce_fin (fun i => -x i.rev) (reflectMatrix B)
    (reflectMatrix_lower B hB) U₁ V₁ a₁ ha₁ hV₂ hU₁ hV₁ hQ₁
  obtain ⟨m,y,b,W,Z,hb,hr,hW,hZ,hq',hlift⟩ := h
  refine ⟨m,y,b,W,Z,hb,?_,hW,hZ,hq',?_⟩
  · change finrank K U₁=finrank K V at hu
    change finrank K V₁=finrank K U at hv
    omega
  · intro k hk
    have he := hlift k hk
    intro z hz
    have hpow (M : Matrix (Fin n) (Fin n) K) (l : ℕ) :
        (M.mulVecLin^l)=(M^l).mulVecLin := by
      induction l with
      | zero => simp; rfl
      | succ l ih => rw [pow_succ,pow_succ,ih,Matrix.mulVecLin_mul]; rfl
    simp_rw [hpow] at he hz ⊢
    exact reflectMatrix_threshold B (k+1) he z hz


end
end RKResearch.Certified.Graded.Chronological
