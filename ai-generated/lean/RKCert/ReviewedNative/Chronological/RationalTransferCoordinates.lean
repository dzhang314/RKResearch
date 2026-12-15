module

public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Free

public section

/-! # Coordinates of an invertible transfer to a translated plane -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix

/-- Put a nonzero rational pencil plane and its invertible translated
transfer into finite column coordinates. The target uses the shifted
columns of the same chosen basis, not a separately chosen basis. -/
theorem rationalPencil_transfer_coordinates
    {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (Q T D : Matrix κ ι K) (a : K) (R : Submodule (RatFunc K) (ι → RatFunc K))
    (nz : R ≠ ⊥) (pencil : R ≤ rationalPencilKernel T D 0)
    (E : R ≃ₗ[RatFunc K] R.map (parameterShiftVec ι a))
    (eq : ∀ v : R, rationalRead Q (E v) = rationalRead T v) :
    let r := finrank (RatFunc K) R
    0 < r ∧
      ∃ (U : Matrix ι (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        Function.Injective U.mulVecLin ∧ LinearMap.range U.mulVecLin = R ∧ IsUnit G ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K))) * (U.map (parameterShift a)) * G =
          (T.map (algebraMap K (RatFunc K))) * U := by
  classical
  let F := RatFunc K
  let r := finrank F R
  have rp : 0 < r := Nat.pos_of_ne_zero fun h => nz (Submodule.finrank_eq_zero.mp h)
  let b := (Module.finBasis F R).equivFun.symm
  let Umap := R.subtype.comp b.toLinearMap
  let U := Umap.toMatrix'
  have Uread : U.mulVecLin = Umap := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec Umap v
  have Uf : Function.Injective U.mulVecLin :=
    Uread ▸ (Subtype.val_injective.comp b.injective)
  have Uimage : LinearMap.range U.mulVecLin = R := by
    ext v
    rw [Uread, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact (b x).property
    · intro h
      refine ⟨b.symm ⟨v,h⟩, ?_⟩
      change (b (b.symm ⟨v,h⟩) : ι → F) = v
      rw [b.apply_symm_apply]
  let σ := (parameterShift a).toRingHom
  let V := U.map σ
  have transport (x : Fin r → F) :
      V.mulVecLin (parameterShiftVec (Fin r) a x) = parameterShiftVec ι a (U.mulVecLin x) := by
    funext i
    have sx : parameterShiftVec (Fin r) a x = σ ∘ x :=
      funext fun j => parameterShiftVec_apply a x j
    rw [sx, parameterShiftVec_apply]
    exact (RingHom.map_mulVec σ U x i).symm
  have shift_inj : Function.Injective (parameterShiftVec ι a) := by
    intro v w h
    funext i
    apply (parameterShift a).injective
    simpa only [parameterShiftVec_apply] using congrFun h i
  have shift_inv (x : Fin r → F) :
      parameterShiftVec (Fin r) a (parameterShiftVec (Fin r) (-a) x) = x := by
    rw [parameterShiftVec_add, add_neg_cancel, parameterShiftVec_zero]
  have Vmem (x : Fin r → F) : V.mulVecLin x ∈ R.map (parameterShiftVec ι a) := by
    rw [← shift_inv x, transport, Uread]
    exact Submodule.mem_map_of_mem (b (parameterShiftVec (Fin r) (-a) x)).property
  let Vmap := V.mulVecLin.codRestrict (R.map (parameterShiftVec ι a)) Vmem
  have Vinj : Function.Injective Vmap := by
    intro x y e
    have er : V.mulVecLin x = V.mulVecLin y := congrArg Subtype.val e
    have shift :
        parameterShiftVec ι a (U.mulVecLin (parameterShiftVec (Fin r) (-a) x)) =
          parameterShiftVec ι a (U.mulVecLin (parameterShiftVec (Fin r) (-a) y)) := by
      rw [← transport, ← transport, shift_inv, shift_inv, er]
    have same := congrArg (parameterShiftVec (Fin r) a) (Uf (shift_inj shift))
    rwa [shift_inv, shift_inv] at same
  have Vsurj : Function.Surjective Vmap := by
    intro w
    obtain ⟨v,hv,hw⟩ := Submodule.mem_map.mp w.property
    let x := b.symm ⟨v,hv⟩
    refine ⟨parameterShiftVec (Fin r) a x, Subtype.ext ?_⟩
    change V.mulVecLin (parameterShiftVec (Fin r) a x) = w.val
    rw [transport, Uread]
    change parameterShiftVec ι a (b x : ι → F) = w.val
    simpa only [x, b.apply_symm_apply] using hw
  let Vbasis := LinearEquiv.ofBijective Vmap ⟨Vinj, Vsurj⟩
  let lg := (b.trans E).trans Vbasis.symm
  let G := lg.toLinearMap.toMatrix'
  have Gread : G.mulVecLin = lg.toLinearMap :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec lg.toLinearMap v
  have GU : IsUnit G := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective G.mulVecLin
    rw [Gread]
    exact lg.injective
  refine ⟨rp, U, G, Uf, Uimage, GU, ?_, ?_⟩
  · intro j
    apply pencil
    have col : (fun i => U i j) = U.mulVecLin (Pi.single j 1) := by
      funext i
      simp [Matrix.mulVec_single]
    rw [col, Uread]
    exact (b (Pi.single j 1)).property
  · apply Matrix.toLin'.injective
    change (((Q.map (algebraMap K F))*V)*G).mulVecLin = ((T.map (algebraMap K F))*U).mulVecLin
    apply LinearMap.ext
    intro x
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Gread, Uread]
    have action : V.mulVecLin (lg x) = (E (b x) : ι → F) := by
      change (Vbasis (Vbasis.symm (E (b x))) : ι → F) = (E (b x) : ι → F)
      exact congrArg Subtype.val (Vbasis.apply_symm_apply _)
    change rationalRead Q (V.mulVecLin (lg x)) = rationalRead T (b x)
    rw [action]
    exact eq (b x)

end RKResearch.Certified.Graded.Chronological
