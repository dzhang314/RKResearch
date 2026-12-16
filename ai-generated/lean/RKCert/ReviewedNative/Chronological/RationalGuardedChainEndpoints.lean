module

public import RKCert.ReviewedNative.Chronological.RationalChainCommonFrame
public import RKCert.ReviewedNative.Chronological.RationalChainDecode

public section

/-! # The entire rational guarded kernel is read by its final state -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

/-- Once the translated start flag is fixed and split into its
dead and moving parts, the literal final-state projection of the
guarded rational kernel is a linear equivalence onto the moved
complement in the final frame. -/
theorem guardedRationalChain_final_equiv_of_moving_complement
    {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι] {t : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (R S H : Submodule (RatFunc K) (ι → RatFunc K)) (positive : 0 < t) :
    let T' := rationalRead T.toMatrix'
    let K₀ := rationalPencilKernel T.toMatrix' D.toMatrix' 0
    let A := (rationalRead Q.toMatrix').comp (parameterShiftVec ι (1 : K))
    S = shiftedStarts A T' K₀ t →
    H ⊔ R = S → S ⊓ T'.ker = H → Disjoint K₀ A.ker →
    Disjoint R T'.ker → R.map A = R.map T' →
    IsCompl (rationalRead G.toMatrix').ker H →
    let E := ((shiftedChainPencil (t := t) Q T D G).map
      (algebraMap (Polynomial K) (RatFunc K))).mulVecLin.ker
    let Z := R.map (parameterShiftVec ι (t:K))
    ∃ L : E ≃ₗ[RatFunc K] Z,
      ∀ v : E, (L v : ι → RatFunc K) = fun j => v.val (Fin.last t,j) := by
  classical
  intro T' K₀ A stable cover dead visible tVisible image guard E Z
  let F := RatFunc K
  have sk : S ≤ K₀ := by
    rw [stable]
    simpa only [shiftedStarts_zero] using shiftedStarts_antitone A T' K₀ (Nat.zero_le t)
  have rk : R ≤ K₀ := (show R ≤ S from cover ▸ le_sup_right).trans sk
  have hk : H ≤ K₀ := (show H ≤ S from cover ▸ le_sup_left).trans sk
  have hd : H ≤ T'.ker := dead ▸ inf_le_right
  let raw (v : E) (i : ℕ) : ι → F :=
    if h : i ≤ t then fun j => v.val (⟨i,Nat.lt_succ_of_le h⟩,j) else 0
  let frame (v : E) (i : ℕ) : ι → F := parameterShiftVec ι (-(i:K)) (raw v i)
  let read : E →ₗ[F] (ι → F) :=
    (LinearMap.funLeft F F (fun j => (Fin.last t,j))).comp E.subtype
  have chain (v : E) : CommonFrameChain A T' K₀ t (frame v) := by
    obtain ⟨prim,step,_⟩ :=
      (shiftedChainPencil_rational_iff Q T D G (fun i j => v.val (i,j))).mp v.property
    apply rational_chain_common_frame Q.toMatrix' T.toMatrix' D.toMatrix' (raw v)
    · intro i hi
      simpa only [raw,dite_eq_left hi] using prim ⟨i,Nat.lt_succ_of_le hi⟩
    · intro i hi
      let j : Fin t := ⟨i,hi⟩
      have e₀ : raw v i = fun k => v.val (j.castSucc,k) := by
        simp only [raw,dite_eq_left hi.le]
        exact congrArg (fun h : Fin (t+1) => fun k => v.val (h,k)) (Fin.ext rfl)
      have e₁ : raw v (i+1) = fun k => v.val (j.succ,k) := by
        simp only [raw,dite_eq_left (Nat.succ_le_of_lt hi)]
        exact congrArg (fun h : Fin (t+1) => fun k => v.val (h,k)) (Fin.ext rfl)
      rw [e₀,e₁]
      exact step j
  have first (v : E) : frame v 0 ∈ S := by
    rw [stable]
    exact (chain v).first_mem_shiftedStarts
  have framedGuard (v : E) : frame v 0 ∈ (rationalRead G.toMatrix').ker := by
    have g := ((shiftedChainPencil_rational_iff Q T D G
      (fun i j => v.val (i,j))).mp v.property).2.2
    apply LinearMap.mem_ker.mpr
    change rationalRead G.toMatrix' (parameterShiftVec ι (-(↑(0:ℕ):K)) (raw v 0)) = 0
    have e : parameterShiftVec ι (-(↑(0:ℕ):K)) (raw v 0) = raw v 0 := by
      funext i
      rw [parameterShiftVec_apply,Nat.cast_zero,neg_zero,parameterShift_zero]
    rw [e]
    have zeroRaw : raw v 0 = fun j => v.val ((0 : Fin (t+1)),j) := by
      simp only [raw,dite_eq_left (Nat.zero_le _)]
      exact congrArg (fun i : Fin (t+1) => fun j => v.val (i,j)) (Fin.ext (by simp))
    rwa [zeroRaw]
  have unframe (v : E) (i : ℕ) :
      parameterShiftVec ι (i:K) (frame v i) = raw v i := by
    unfold frame
    rw [parameterShiftVec_add,add_neg_cancel,parameterShiftVec_zero]
  have read_eq (v : E) : read v = parameterShiftVec ι (t:K) (frame v t) := by
    rw [unframe]
    funext j
    simp only [raw,dite_eq_left le_rfl]
    rfl
  have toZ (v : E) : read v ∈ Z := by
    rw [read_eq]
    exact Submodule.mem_map_of_mem ((chain v).mem_moving_of_positive
      (first v) cover sk hd visible image t positive le_rfl)
  let f := read.codRestrict Z toZ
  have inj : Function.Injective f := by
    intro v w h
    have e : read v = read w := congrArg Subtype.val h
    have endSame : frame v t = frame w t := by
      rw [read_eq,read_eq] at e
      funext i
      apply (parameterShift (t:K)).injective
      simpa only [parameterShiftVec_apply] using congrFun e i
    have eq (i : ℕ) (hi : i ≤ t) : frame v i = frame w i :=
      (chain v).eq_of_same_guarded_end (chain w) (first v) (first w) (framedGuard v) (framedGuard w)
        cover sk dead visible tVisible image guard.disjoint endSame i hi
    apply Subtype.ext
    funext ij
    rcases ij with ⟨i,j⟩
    have h' := congrArg (parameterShiftVec ι (i.val:K)) (eq i.val (Nat.le_of_lt_succ i.isLt))
    rw [unframe,unframe] at h'
    simpa only [raw,dite_eq_left (Nat.le_of_lt_succ i.isLt)] using congrFun h' j
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨z,hz,eq⟩ := Submodule.mem_map.mp w.property
    obtain ⟨r,chain,head,last⟩ := exists_guarded_commonFrameChain_to_moving rk hk hd
      guard image positive hz
    obtain ⟨prim,step⟩ := rational_chain_of_common_frame Q.toMatrix' T.toMatrix' D.toMatrix' r chain
    let v (ij : Fin (t+1) × ι) : F := parameterShiftVec ι (ij.1.val:K) (r ij.1.val) ij.2
    have vm : v ∈ E := by
      apply (shiftedChainPencil_rational_iff Q T D G
        (fun i => parameterShiftVec ι (i.val:K) (r i.val))).mpr
      refine ⟨fun i => prim i.val (Nat.le_of_lt_succ i.isLt), fun i => step i.val i.isLt, ?_⟩
      change rationalRead G.toMatrix' (parameterShiftVec ι (↑(0:ℕ):K) (r 0)) = 0
      have e : parameterShiftVec ι (↑(0:ℕ):K) (r 0) = r 0 := by
        funext i
        rw [parameterShiftVec_apply,Nat.cast_zero,parameterShift_zero]
      rw [e]
      exact LinearMap.mem_ker.mp head
    refine ⟨⟨v,vm⟩, Subtype.ext ?_⟩
    change parameterShiftVec ι (t:K) (r t) = w.val
    rwa [last]
  exact ⟨LinearEquiv.ofBijective f ⟨inj,onto⟩, fun _ => rfl⟩

end RKResearch.Certified.Graded.Chronological
