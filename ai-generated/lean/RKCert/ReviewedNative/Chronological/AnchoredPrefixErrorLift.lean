module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestrictionCoordinates
public import RKCert.ReviewedNative.Chronological.RationalReadKernelDimensions

public section

/-! # Exact error lifts from a detecting prefix

A lift defined on all head coordinates agrees with the inverse
restriction on actual errors, before and after scalar extension. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K] {n b c : ℕ}

/-- A constant restriction which detects an error subspace has a
linear inverse on its image, extended to the whole smaller read. -/
theorem exists_linear_error_lift {I J : Type*}
    (A : Submodule K (I → K)) (R : (I → K) →ₗ[K] (J → K))
    (detect : Disjoint A R.ker) :
    ∃ E : (J → K) →ₗ[K] (I → K),
      (∀ w, E w∈A) ∧
      (∀ w∈A, E (R w)=w) ∧
      ∀ u∈A.map R, R (E u)=u := by
  let p := R.domRestrict A
  have inject : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    apply (Submodule.mem_bot K).mpr
    apply Subtype.ext
    apply Submodule.disjoint_def.mp detect w.val w.property
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hw)
  obtain ⟨L,hJ⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inject)
  let E := A.subtype.comp L
  have exactOn (w : I → K) (hw : w ∈ A) : E (R w) = w :=
    congrArg Subtype.val (LinearMap.congr_fun hJ ⟨w,hw⟩)
  refine ⟨E,(fun w => (L w).property),exactOn,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rw [exactOn v hv]

/-- Invert the restriction on the error space and extend the inverse
linearly to all head coordinates. -/
theorem exists_physicalPrefix_error_lift (W : Submodule K (Fin n → K)) (bc : b ≤ c)
    (detect : Disjoint (prefixErrors W c) (physicalPrefixRestriction bc).ker) :
    ∃ E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K),
      (∀ w, E w ∈ prefixErrors W c) ∧
      (∀ w ∈ prefixErrors W c, E (physicalPrefixRestriction bc w) = w) ∧
      ∀ u ∈ prefixErrors W b, physicalPrefixRestriction bc (E u) = u := by
  let A := prefixErrors W c
  let R := physicalPrefixRestriction (K := K) (n := n) bc
  obtain ⟨E,into,exactOn,sectionOn⟩ := exists_linear_error_lift A R detect
  refine ⟨E,into,exactOn,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact sectionOn _ ⟨_,⟨v,hv,rfl⟩,rfl⟩

/-- A constant error read reconstructs a rational vector in the
error kernel whenever it reconstructs the base-field errors. -/
theorem linear_rational_error_reconstruct
    {I J κ : Type*} [Fintype I] [Fintype J] [Fintype κ] [DecidableEq I] [DecidableEq J] [DecidableEq κ]
    (A : Submodule K (I → K)) (R : (I → K) →ₗ[K] (J → K))
    (L : ((I → K) ⧸ A) ≃ₗ[K] (κ → K))
    (E : (J → K) →ₗ[K] (I → K))
    (exactOn : ∀ w∈A, E (R w)=w) (v : I → RatFunc K) :
    let Q := (L.toLinearMap.comp A.mkQ).toMatrix'
    rationalRead Q v=0 → rationalRead E.toMatrix' (rationalRead R.toMatrix' v)=v := by
  classical
  intro Q hz
  let Z : (I → K) →ₗ[K] (I → K) :=
    LinearMap.id - E.comp (R)
  have killed : A ≤ Z.ker := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    change w - E (R w) = 0
    rw [exactOn w hw,sub_self]
  let F := (A.liftQ Z killed).comp L.symm.toLinearMap
  have eq : F.comp (L.toLinearMap.comp A.mkQ) = Z := by
    apply LinearMap.ext
    intro w
    change (A.liftQ Z killed) (L.symm (L (A.mkQ w))) = Z w
    rw [L.symm_apply_apply]
    exact LinearMap.congr_fun (A.liftQ_mkQ Z killed) w
  have factor : F.toMatrix' * Q = 1 - E.toMatrix' * R.toMatrix' := by
    rw [← LinearMap.toMatrix'_comp,eq]
    change (LinearMap.id - E.comp (R)).toMatrix' = _
    rw [map_sub,LinearMap.toMatrix'_id,LinearMap.toMatrix'_comp]
  have z := congrArg (fun M : Matrix I I K =>
    rationalRead M v) factor
  rw [rationalRead_mul,LinearMap.comp_apply,hz,map_zero] at z
  let τ := algebraMap K (RatFunc K)
  change 0 = (((1 - E.toMatrix'*R.toMatrix').map τ).mulVecLin) v at z
  have mapSub : ((1 - E.toMatrix'*R.toMatrix' : Matrix I I K).map τ) =
      (1 : Matrix I I K).map τ - (E.toMatrix'*R.toMatrix').map τ := by
    ext i j
    exact map_sub τ _ _
  rw [mapSub,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_mul,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at z
  exact (sub_eq_zero.mp z.symm).symm

/-- A constant linear identity on the prefix errors reconstructs
every rational vector killed by the terminal quotient. -/
theorem physicalPrefix_rational_error_reconstruct
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Submodule K (Fin n → K)) (bc : b ≤ c)
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (E : (PhysicalPrefix n b → K) →ₗ[K] (PhysicalPrefix n c → K))
    (exactOn : ∀ w ∈ prefixErrors W c, E (physicalPrefixRestriction bc w) = w)
    (v : PhysicalPrefix n c → RatFunc K) :
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let R := (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'
    rationalRead Q v = 0 → rationalRead E.toMatrix' (rationalRead R v) = v := by
  classical
  intro Q R hz
  let A := prefixErrors W c
  exact linear_rational_error_reconstruct A (physicalPrefixRestriction bc) L E exactOn v hz

end RKResearch.Certified.Graded.Chronological
