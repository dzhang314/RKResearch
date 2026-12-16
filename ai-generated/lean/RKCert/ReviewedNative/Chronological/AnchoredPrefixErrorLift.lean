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
  let p := R.domRestrict A
  have inject : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    apply (Submodule.mem_bot K).mpr
    apply Subtype.ext
    apply Submodule.disjoint_def.mp detect w.val w.property
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hw)
  obtain ⟨J,hJ⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inject)
  let E := A.subtype.comp J
  have exactOn (w : PhysicalPrefix n c → K) (hw : w ∈ A) : E (R w) = w :=
    congrArg Subtype.val (LinearMap.congr_fun hJ ⟨w,hw⟩)
  refine ⟨E,(fun w => (J w).property),exactOn,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  let w := (LinearMap.funLeft K K (Subtype.val : PhysicalPrefix n c → Fin n)) v
  have hw : w ∈ A := ⟨v,hv,rfl⟩
  change R (E (R w)) = R w
  rw [exactOn w hw]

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
  let Z : (PhysicalPrefix n c → K) →ₗ[K] (PhysicalPrefix n c → K) :=
    LinearMap.id - E.comp (physicalPrefixRestriction bc)
  have killed : A ≤ Z.ker := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    change w - E (physicalPrefixRestriction bc w) = 0
    rw [exactOn w hw,sub_self]
  let F := (A.liftQ Z killed).comp L.symm.toLinearMap
  have eq : F.comp (L.toLinearMap.comp A.mkQ) = Z := by
    apply LinearMap.ext
    intro w
    change (A.liftQ Z killed) (L.symm (L (A.mkQ w))) = Z w
    rw [L.symm_apply_apply]
    exact LinearMap.congr_fun (A.liftQ_mkQ Z killed) w
  have factor : F.toMatrix' * Q = 1 - E.toMatrix' * R := by
    rw [← LinearMap.toMatrix'_comp,eq]
    change (LinearMap.id - E.comp (physicalPrefixRestriction bc)).toMatrix' = _
    rw [map_sub,LinearMap.toMatrix'_id,LinearMap.toMatrix'_comp]
  have z := congrArg (fun M : Matrix (PhysicalPrefix n c) (PhysicalPrefix n c) K =>
    rationalRead M v) factor
  rw [rationalRead_mul,LinearMap.comp_apply,hz,map_zero] at z
  let τ := algebraMap K (RatFunc K)
  change 0 = (((1 - E.toMatrix'*R).map τ).mulVecLin) v at z
  let I := PhysicalPrefix n c
  have mapSub : ((1 - E.toMatrix'*R : Matrix I I K).map τ) =
      (1 : Matrix I I K).map τ - (E.toMatrix'*R).map τ := by
    ext i j
    exact map_sub τ _ _
  rw [mapSub,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_mul,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at z
  exact (sub_eq_zero.mp z.symm).symm

end RKResearch.Certified.Graded.Chronological
