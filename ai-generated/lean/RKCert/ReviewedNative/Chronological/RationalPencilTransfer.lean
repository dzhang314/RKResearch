module

public import RKCert.ReviewedNative.Chronological.RationalNoPredecessor
public import RKCert.ReviewedNative.Chronological.StableShiftedTransfer

public section

/-! # Invertible transfer between rational primitive pencil kernels -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix

private theorem readEquivToImage {F V U : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup U] [Module F U] (A : V →ₗ[F] U) (R : Submodule F V) (Y : Submodule F U)
    (vis : Disjoint R A.ker) (image : R.map A = Y) :
    ∃ e : R ≃ₗ[F] Y, ∀ v : R, (e v : U) = A v := by
  let f := (A.domRestrict R).codRestrict Y fun v => by
    change A (v : V) ∈ Y
    rw [← image]
    exact Submodule.mem_map_of_mem v.property
  have inj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    exact (LinearMap.disjoint_ker_iff_injOn.mp vis) u.property v.property (congrArg Subtype.val h)
  have onto : Function.Surjective f := by
    intro y
    have hy : (y : U) ∈ R.map A := by rw [image]; exact y.property
    obtain ⟨u,hu,eq⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨u,hu⟩,Subtype.ext eq⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

/-- A live chain with enough steps pays for a fixed start space.
Leading visibility and rational no-predecessor then give a nonzero
moving plane and a linear isomorphism to its shifted plane which
intertwines the predecessor and quotient reads. -/
theorem rationalPencil_invertible_transfer_of_live_chain
    {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (Q T D : Matrix κ ι K) {t : ℕ} (r : Fin (t+1) → ι → RatFunc K)
    (primitive : ∀ i : Fin (t+1), r i ∈ rationalPencilKernel T D (i.val : K))
    (step : ∀ i : Fin t, rationalRead Q (r i.succ) = rationalRead T (r i.castSucc))
    (live : r 0 ∉ ((rationalRead D).ker ⊓ (rationalRead T).ker :
      Submodule (RatFunc K) (ι → RatFunc K)))
    (paid : finrank (RatFunc K) (rationalPencilKernel T D 0) ≤
      finrank (RatFunc K) ((rationalRead D).ker ⊓ (rationalRead T).ker :
        Submodule (RatFunc K) (ι → RatFunc K)) + t)
    (visible : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (no_pred : Disjoint ((rationalPencilKernel T D 0).map (rationalRead T))
      (((rationalRead D).ker ⊓ (rationalRead T).ker :
        Submodule (RatFunc K) (ι → RatFunc K)).map (rationalRead Q))) :
    ∃ R : Submodule (RatFunc K) (ι → RatFunc K),
      R ≠ ⊥ ∧ R ≤ rationalPencilKernel T D 0 ∧
      Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) R ∧
      ∃ E : R ≃ₗ[RatFunc K] R.map (parameterShiftVec ι (1:K)),
        ∀ v : R, rationalRead Q (E v) = rationalRead T v := by
  let H := (rationalRead D).ker ⊓ (rationalRead T).ker
  let K₀ := rationalPencilKernel T D 0
  let σ := parameterShiftVec ι (1:K)
  let A := (rationalRead Q).comp σ
  let S := shiftedStarts A (rationalRead T) K₀
  have hK : H ≤ K₀ := by
    intro v hv
    apply (mem_rationalPencilKernel T D 0 v).mpr
    rw [LinearMap.mem_ker.mp hv.1,LinearMap.mem_ker.mp hv.2,smul_zero]
  have hT : H ≤ (rationalRead T).ker := inf_le_right
  let u (i : ℕ) := if h : i < t+1 then r ⟨i,h⟩ else 0
  have prim_u (i : ℕ) (hi : i≤t) : u i ∈ rationalPencilKernel T D (i:K) := by
    simpa only [u,dite_eq_left (Nat.lt_succ_of_le hi)] using primitive ⟨i,Nat.lt_succ_of_le hi⟩
  have step_u (i : ℕ) (hi : i<t) : rationalRead Q (u (i+1)) = rationalRead T (u i) := by
    let j : Fin t := ⟨i,hi⟩
    have next : u (i+1) = r j.succ := by
      simp only [u,dite_eq_left (Nat.succ_lt_succ hi)]
      exact congrArg r (Fin.ext rfl)
    have now : u i = r j.castSucc := by
      simp only [u,dite_eq_left (Nat.lt_succ_of_lt hi)]
      exact congrArg r (Fin.ext rfl)
    rw [next,now]
    exact step j
  have live_u : u 0 ∉ H := by
    have eq : u 0 = r 0 := dite_eq_left (Nat.zero_lt_succ t)
    rw [eq]
    exact live
  have witness : ∃ a < t, H < S a ∧ S (a+1) = S a :=
    exists_rationalChain_fixed Q T D hK hT u prim_u step_u live_u paid
  obtain ⟨a,_,proper,fixed⟩ := witness
  have sK : S a ≤ K₀ := by
    simpa only [shiftedStarts_zero] using
      shiftedStarts_antitone A (rationalRead T) K₀ (Nat.zero_le a)
  have dead_exact : K₀ ⊓ (rationalRead T).ker = H := by
    apply le_antisymm _ (le_inf hK hT)
    intro v hv
    have q := (mem_rationalPencilKernel T D 0 v).mp hv.1
    rw [LinearMap.mem_ker.mp hv.2,map_zero,add_zero] at q
    exact ⟨LinearMap.mem_ker.mpr ((smul_eq_zero_iff_right RatFunc.X_ne_zero).mp q.symm),hv.2⟩
  have dead_S : S a ⊓ (rationalRead T).ker = H :=
    le_antisymm ((inf_le_inf_right _ sK).trans dead_exact.le) (le_inf proper.le hT)
  have ready : (S a).map (rationalRead T) ≤ (S a).map A := by
    rintro _ ⟨v,hv,rfl⟩
    have advance : v ∈ S (a+1) := by rw [fixed]; exact hv
    obtain ⟨_,w,hw,eq⟩ := (mem_shiftedStarts_succ A (rationalRead T) K₀).mp advance
    exact ⟨w,hw,eq⟩
  have shift_K : K₀.map σ = rationalPencilKernel T D 1 := by
    simpa only [add_zero] using map_rationalPencilKernel T D (1:K) 0
  have shift_S : (S a).map σ ≤ rationalPencilKernel T D 1 :=
    (Submodule.map_mono sK).trans shift_K.le
  have read_Q := rationalPencil_disjoint_read Q T D (1:K) visible
  have vis_A : Disjoint (S a) A.ker := by
    apply Submodule.disjoint_def.mpr
    intro v hv hz
    have q := Submodule.disjoint_def.mp read_Q (σ v)
      (shift_S (Submodule.mem_map_of_mem hv)) hz
    funext i
    apply (parameterShift (1:K)).injective
    simpa only [σ,parameterShiftVec_apply,map_zero,Pi.zero_apply] using congrFun q i
  have shift_H : H.map A ≤ H.map (rationalRead Q) := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨σ v,⟨?_,?_⟩,rfl⟩
    · apply LinearMap.mem_ker.mpr
      change rationalRead D (parameterShiftVec ι (1:K) v) = 0
      rw [parameterShift_rationalRead,LinearMap.mem_ker.mp hv.1,map_zero]
    · apply LinearMap.mem_ker.mpr
      change rationalRead T (parameterShiftVec ι (1:K) v) = 0
      rw [parameterShift_rationalRead,LinearMap.mem_ker.mp hv.2,map_zero]
  obtain ⟨R,nz,apart,cover,vis_T,_,image⟩ := stable_shifted_moving_complement A
    (rationalRead T) (S a) H proper dead_S ready vis_A
    (no_pred.mono (Submodule.map_mono sK) shift_H)
  have sub : R ≤ S a := cover ▸ le_sup_right
  have vis_Q : Disjoint (R.map σ) (rationalRead Q).ker :=
    read_Q.mono_left ((Submodule.map_mono sub).trans shift_S)
  have eq : (R.map σ).map (rationalRead Q) = R.map (rationalRead T) := by
    rw [← Submodule.map_comp]
    exact image
  obtain ⟨eQ,cQ⟩ := readEquivToImage (rationalRead Q) (R.map σ) (R.map (rationalRead T)) vis_Q eq
  obtain ⟨eT,cT⟩ := readEquivToImage (rationalRead T) R (R.map (rationalRead T)) vis_T rfl
  refine ⟨R,nz,sub.trans sK,apart,eT.trans eQ.symm,fun v => ?_⟩
  change rationalRead Q (eQ.symm (eT v)) = rationalRead T v
  rw [← cQ, eQ.apply_symm_apply, cT]

end RKResearch.Certified.Graded.Chronological
