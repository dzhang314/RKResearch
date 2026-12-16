module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

public section

/-! # Saturating a specified row space by clock fibers -/

namespace RKResearch.Certified.Graded.Chronological

open Module

/-- Same-clock preimages and killed rows both in a specified carrier
fill twice the new-row rank. If they fill its entire dimension, the
carrier is invariant under the clock and the operator is a full
square-zero arrow on it. The carrier is not assumed invariant. -/
theorem scoped_clock_saturation {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (X D : F →ₗ[K] F) (U W : Submodule K F)
    (into : U ≤ W) (half : 2*finrank K U = finrank K W)
    (span : ∀ A : Submodule K F, (∀ t : K, U ⊓ (X-t • LinearMap.id).ker ≤ A) → U ≤ A)
    (fiber : ∀ t : K, let H := (X-t • LinearMap.id).ker
      U ⊓ H ≤ (H ⊓ W).map D ⊓ D.ker) :
    W ≤ W.comap X ∧ W.map D=U ∧ W ⊓ D.ker=U ∧ W ≤ (D.comp X-X.comp D).ker := by
  let C := (D.comp X-X.comp D).ker
  let H (t : K) := (X-t • LinearMap.id).ker
  let V (t : K) := (H t ⊓ W) ⊓ C
  let A := ⨆ t, V t
  have aW : A ≤ W := iSup_le fun _ => inf_le_left.trans inf_le_right
  have aC : A ≤ C := iSup_le fun _ => inf_le_right
  have paid : U ≤ A.map D ⊓ (A ⊓ D.ker) := by
    apply span
    intro t v hv
    have eq : X v=t • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv.2)
    obtain ⟨⟨w,hw,rfl⟩,kill⟩ := fiber t hv
    have wt : X w=t • w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw.1)
    have zero : D (D w)=0 := LinearMap.mem_ker.mp kill
    have wc : w∈C := by
      apply LinearMap.mem_ker.mpr
      change D (X w)-X (D w)=0
      rw [wt,map_smul,eq,sub_self]
    have vc : D w∈C := by
      apply LinearMap.mem_ker.mpr
      change D (X (D w))-X (D (D w))=0
      rw [eq,map_smul,zero,smul_zero,map_zero,sub_self]
    exact ⟨⟨w,(le_iSup V t) ⟨hw,wc⟩,rfl⟩,
      (le_iSup V t) ⟨⟨hv.2,into hv.1⟩,vc⟩,kill⟩
  have cost := (D.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (A.equivSubtypeMap (D.ker.comap A.subtype)).finrank_eq, Submodule.map_comap_subtype] at cost
  have left := Submodule.finrank_mono (paid.trans inf_le_left)
  have right := Submodule.finrank_mono (paid.trans inf_le_right)
  have cap := Submodule.finrank_mono aW
  have exactA : A=W := Submodule.eq_of_le_of_finrank_le aW (by omega)
  have exactImage : A.map D=U :=
    (Submodule.eq_of_le_of_finrank_le (paid.trans inf_le_left) (by omega)).symm
  have exactKernel : A ⊓ D.ker=U :=
    (Submodule.eq_of_le_of_finrank_le (paid.trans inf_le_right) (by omega)).symm
  have stable : A ≤ A.comap X := by
    apply iSup_le
    intro t v hv
    change X v∈A
    have xt : X v=t • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv.1.1)
    rw [xt]
    exact A.smul_mem t ((le_iSup V t) hv)
  rw [← exactA]
  exact ⟨stable,exactImage,exactKernel,aC⟩

end RKResearch.Certified.Graded.Chronological
