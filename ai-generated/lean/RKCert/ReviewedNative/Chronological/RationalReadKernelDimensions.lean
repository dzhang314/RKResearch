module

public import RKCert.ReviewedNative.Chronological.RationalPencilRead
import Mathlib.LinearAlgebra.Dimension.Free

public section

/-! # Exact scalar extension of a constant kernel

Lift a basis of the ground-field kernel. Its coordinate matrix stays
injective, and still maps into the kernel after scalar extension.
The mixed leading rank theorem supplies the opposite inequality. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module
open scoped Matrix

variable {K ι κ η : Type*} [Field K] [Fintype ι]

@[simp] theorem rationalRead_zero :
    rationalRead (0 : Matrix κ ι K) = 0 := by simp [rationalRead]

theorem rationalRead_mul [Fintype η] (A : Matrix κ η K) (B : Matrix η ι K) :
    rationalRead (A*B) = (rationalRead A).comp (rationalRead B) := by
  change ((A*B).map (algebraMap K (RatFunc K))).mulVecLin = _
  rw [Matrix.map_mul,Matrix.mulVecLin_mul]

private theorem rationalPencilKernel_zero_clock (D : Matrix κ ι K) :
    rationalPencilKernel 0 D 0 = (rationalRead D).ker := by
  apply Submodule.ext
  intro v
  rw [mem_rationalPencilKernel,LinearMap.mem_ker]
  simp only [rationalRead_zero,LinearMap.zero_apply,map_zero,add_zero]
  exact eq_comm.trans (smul_eq_zero_iff_right RatFunc.X_ne_zero)

private theorem ground_ker_finrank_le_rational (D : Matrix κ ι K) [Fintype κ] :
    finrank K D.mulVecLin.ker ≤ finrank (RatFunc K) (rationalRead D).ker := by
  classical
  let H := D.mulVecLin.ker
  let h := finrank K H
  let e : (Fin h → K) ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by simp [h])
  let b := H.subtype.comp e.toLinearMap
  let E := b.toMatrix'
  have read : E.mulVecLin = b := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec b v
  have killed : D*E = 0 := by
    apply Matrix.toLin'.injective
    change (D*E).mulVecLin = (0 : Matrix κ (Fin h) K).mulVecLin
    rw [Matrix.mulVecLin_mul, read, Matrix.mulVecLin_zero]
    exact LinearMap.ext fun v => LinearMap.mem_ker.mp (e v).property
  have kerE : E.mulVecLin.ker = ⊥ := by
    rw [read]
    exact LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.injective)
  have sep : Disjoint E.mulVecLin.ker E.mulVecLin.ker := by
    apply disjoint_iff.mpr
    rw [inf_idem,kerE]
  have kr := (rationalRead_disjoint_read E E sep).eq_bot
  rw [inf_idem] at kr
  have inject := LinearMap.ker_eq_bot.mp kr
  have into : LinearMap.range (rationalRead E) ≤ (rationalRead D).ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ((rationalRead D).comp (rationalRead E)) v = 0
    rw [← rationalRead_mul,killed,rationalRead_zero,LinearMap.zero_apply]
  have dim := LinearMap.finrank_range_of_inj inject
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  exact dim.symm.le.trans (Submodule.finrank_mono into)

/-- A constant finite matrix has exactly the same nullity after
extension to the rational function field. -/
theorem rationalRead_ker_finrank_eq [Fintype κ] (D : Matrix κ ι K) :
    finrank (RatFunc K) (rationalRead D).ker = finrank K D.mulVecLin.ker := by
  apply le_antisymm _ (ground_ker_finrank_le_rational D)
  have h := rationalPencil_jointKernel_finrank_le (0 : Matrix κ ι K) 0 D 0
  rw [rationalPencilKernel_zero_clock,rationalRead_zero,Matrix.mulVecLin_zero,
    LinearMap.ker_zero,LinearMap.ker_zero,inf_top_eq,inf_top_eq] at h
  exact h

/-- The common dead space of two constant reads also keeps its
dimension under rational scalar extension. -/
theorem rationalRead_jointKernel_finrank_eq [Fintype κ] [Fintype η]
    (D : Matrix κ ι K) (T : Matrix η ι K) :
    finrank (RatFunc K) ((rationalRead D).ker ⊓ (rationalRead T).ker :
      Submodule (RatFunc K) (ι → RatFunc K)) =
    finrank K (D.mulVecLin.ker ⊓ T.mulVecLin.ker : Submodule K (ι → K)) := by
  have h := rationalRead_ker_finrank_eq (pencilRowStack D T)
  rw [rationalRead_pencilRowStack_ker,pencilRowStack_ker] at h
  exact h

end RKResearch.Certified.Graded.Chronological
