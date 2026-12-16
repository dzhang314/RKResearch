module

public import RKCert.ReviewedNative.Chronological.RationalGuardedChainEndpoints
public import RKCert.ReviewedNative.Chronological.StableShiftedTransfer
public import RKCert.ReviewedNative.Chronological.RationalReadKernelDimensions

public section

/-! # Choose the moving plane with its exact guarded endpoint -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial

/-- A complement of two joint constant kernels remains a complement
after passing to rational functions. -/
theorem rationalRead_guard_complement {K ι κ η : Type*} [Field K]
    [Fintype ι] [Fintype κ] [Fintype η]
    (D T : Matrix κ ι K) (G : Matrix η ι K)
    (compl : IsCompl G.mulVecLin.ker (D.mulVecLin.ker ⊓ T.mulVecLin.ker)) :
    IsCompl (rationalRead G).ker ((rationalRead D).ker ⊓ (rationalRead T).ker) := by
  classical
  let A := pencilRowStack D T
  have base : IsCompl G.mulVecLin.ker A.mulVecLin.ker := by
    rwa [show A.mulVecLin.ker = _ from pencilRowStack_ker D T]
  rw [← rationalRead_pencilRowStack_ker D T]
  change IsCompl (rationalRead G).ker (rationalRead A).ker
  have sep := rationalRead_disjoint_read A G base.disjoint
  have rank := (G.mulVecLin.ker).finrank_sup_add_finrank_inf_eq A.mulVecLin.ker
  rw [base.sup_eq_top, base.disjoint.eq_bot, finrank_bot, add_zero,
    finrank_top, finrank_fintype_fun_eq_card] at rank
  have ext := ((rationalRead G).ker).finrank_sup_add_finrank_inf_eq (rationalRead A).ker
  rw [sep.eq_bot, finrank_bot, add_zero, rationalRead_ker_finrank_eq G,
    rationalRead_ker_finrank_eq A, ← rank] at ext
  refine isCompl_iff.mpr ⟨sep, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top, finrank_fintype_fun_eq_card]
  exact ext.ge

private theorem linear_equiv_of_equal_ranges {F V U W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (g : U →ₗ[F] W) (fi : Function.Injective f) (gi : Function.Injective g)
    (same : f.range = g.range) :
    ∃ e : V ≃ₗ[F] U, ∀ v, g (e v) = f v := by
  let e₁ := LinearEquiv.ofInjective f fi
  let e₂ := LinearEquiv.ofInjective g gi
  let eq := LinearEquiv.ofEq f.range g.range same
  refine ⟨(e₁.trans eq).trans e₂.symm, ?_⟩
  intro v
  change g (e₂.symm (eq (e₁ v))) = f v
  rw [LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

/-- A live guarded chain paying the codimension gives a nonzero
invertible moving plane and identifies its exact translated
final-state projection with the entire guarded rational kernel. -/
theorem rationalPencil_moving_plane_with_final_equiv
    {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] {t : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (r : ℕ → ι → RatFunc K)
    (primitive : ∀ i ≤ t, r i ∈ rationalPencilKernel T.toMatrix' D.toMatrix' (i:K))
    (step : ∀ i < t, rationalRead Q.toMatrix' (r (i+1)) = rationalRead T.toMatrix' (r i))
    (visible : Disjoint D.ker Q.ker) :
    let T' := rationalRead T.toMatrix'
    let D' := rationalRead D.toMatrix'
    let Q' := rationalRead Q.toMatrix'
    let K₀ := rationalPencilKernel T.toMatrix' D.toMatrix' 0
    let H := D'.ker ⊓ T'.ker
    r 0 ∉ H →
    finrank (RatFunc K) K₀ ≤ finrank (RatFunc K) H + t →
    Disjoint (K₀.map T') (H.map Q') →
    IsCompl (rationalRead G.toMatrix').ker H →
    let E := ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap K[X] (RatFunc K))).mulVecLin.ker
    ∃ R : Submodule (RatFunc K) (ι → RatFunc K),
      R ≠ ⊥ ∧ R ≤ K₀ ∧ Disjoint H R ∧
      (∃ L : R ≃ₗ[RatFunc K] R.map (parameterShiftVec ι (1:K)), ∀ v : R, Q' (L v) = T' v) ∧
      ∃ L : E ≃ₗ[RatFunc K] R.map (parameterShiftVec ι (t:K)),
        ∀ v : E, (L v : ι → RatFunc K) = fun j => v.val (Fin.last t,j) := by
  intro T' D' Q' K₀ H live paid noPred guard E
  let σ := parameterShiftVec ι (1:K)
  let A := Q'.comp σ
  let flag := shiftedStarts A T' K₀
  let S := flag t
  have hK : H ≤ K₀ := by
    intro v hv
    apply (mem_rationalPencilKernel T.toMatrix' D.toMatrix' 0 v).mpr
    rw [LinearMap.mem_ker.mp hv.1, LinearMap.mem_ker.mp hv.2, smul_zero]
  have hT : H ≤ T'.ker := inf_le_right
  obtain ⟨a,at',proper,fixed⟩ :=
    exists_rationalChain_fixed Q.toMatrix' T.toMatrix' D.toMatrix' hK hT r primitive step live paid
  have same : S = flag a := shiftedStarts_fixed_through A T' K₀ at'.le fixed
  have stable : flag (t+1) = S :=
    (shiftedStarts_fixed_through A T' K₀ (at'.le.trans (Nat.le_succ t)) fixed).trans same.symm
  have hS : H < S := same.symm ▸ proper
  have sk : S ≤ K₀ := by
    simpa only [S,flag,shiftedStarts_zero] using shiftedStarts_antitone A T' K₀ (Nat.zero_le t)
  have deadK : K₀ ⊓ T'.ker = H := by
    apply le_antisymm _ (le_inf hK hT)
    intro v hv
    have e := (mem_rationalPencilKernel T.toMatrix' D.toMatrix' 0 v).mp hv.1
    rw [LinearMap.mem_ker.mp hv.2,map_zero,add_zero] at e
    exact ⟨LinearMap.mem_ker.mpr ((smul_eq_zero_iff_right RatFunc.X_ne_zero).mp e.symm), hv.2⟩
  have deadS : S ⊓ T'.ker = H :=
    le_antisymm ((inf_le_inf_right _ sk).trans deadK.le) (le_inf hS.le hT)
  have ready : S.map T' ≤ S.map A := by
    rintro _ ⟨x,hx,rfl⟩
    have mem : x ∈ flag (t+1) := stable.symm ▸ hx
    obtain ⟨_,y,hy,eq⟩ := (mem_shiftedStarts_succ A T' K₀).mp mem
    exact ⟨y,hy,eq⟩
  have shiftK : K₀.map σ = rationalPencilKernel T.toMatrix' D.toMatrix' 1 := by
    simpa only [add_zero] using map_rationalPencilKernel T.toMatrix' D.toMatrix' (1:K) 0
  have ground (J : (ι → K) →ₗ[K] (κ → K)) : J.toMatrix'.mulVecLin = J :=
    LinearMap.ext fun u => LinearMap.toMatrix'_mulVec J u
  have qVis := rationalPencil_disjoint_read Q.toMatrix' T.toMatrix' D.toMatrix' (1:K)
    (by rwa [ground,ground])
  have visK : Disjoint K₀ A.ker := by
    apply Submodule.disjoint_def.mpr
    intro v hv hz
    have q := Submodule.disjoint_def.mp qVis (σ v)
      (shiftK ▸ Submodule.mem_map_of_mem hv) hz
    funext i
    apply (parameterShift (1:K)).injective
    simpa only [σ, parameterShiftVec_apply, map_zero, Pi.zero_apply] using congrFun q i
  have shiftH : H.map A ≤ H.map Q' := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨σ v,⟨?_,?_⟩,rfl⟩
    · apply LinearMap.mem_ker.mpr
      change rationalRead D.toMatrix' (parameterShiftVec ι (1:K) v) = 0
      rw [parameterShift_rationalRead, LinearMap.mem_ker.mp hv.1, map_zero]
    · apply LinearMap.mem_ker.mpr
      change rationalRead T.toMatrix' (parameterShiftVec ι (1:K) v) = 0
      rw [parameterShift_rationalRead, LinearMap.mem_ker.mp hv.2, map_zero]
  obtain ⟨R,nz,apart,cover,visT,_,image⟩ :=
    stable_shifted_moving_complement A T' S H hS deadS ready (visK.mono_left sk)
      (noPred.mono (Submodule.map_mono sk) shiftH)
  have rk : R ≤ K₀ := (show R ≤ S from cover ▸ le_sup_right).trans sk
  have visQ : Disjoint (R.map σ) Q'.ker :=
    qVis.mono_left ((Submodule.map_mono rk).trans shiftK.le)
  have eqRange : (T'.domRestrict R).range = (Q'.domRestrict (R.map σ)).range := by
    rw [LinearMap.range_domRestrict, LinearMap.range_domRestrict, ← Submodule.map_comp]
    exact image.symm
  obtain ⟨move,eq⟩ := linear_equiv_of_equal_ranges (T'.domRestrict R) (Q'.domRestrict (R.map σ))
    (fun _ _ e => Subtype.ext ((LinearMap.disjoint_ker_iff_injOn.mp visT) (Subtype.property _) (Subtype.property _) e))
    (fun _ _ e => Subtype.ext ((LinearMap.disjoint_ker_iff_injOn.mp visQ) (Subtype.property _) (Subtype.property _) e))
    eqRange
  refine ⟨R,nz,rk,apart,⟨move,eq⟩,?_⟩
  exact guardedRationalChain_final_equiv_of_moving_complement Q T D G R S H
    (Nat.zero_lt_of_lt at') rfl cover deadS visK visT image guard

end RKResearch.Certified.Graded.Chronological
