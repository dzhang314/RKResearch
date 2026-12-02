module

public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A two-coordinate affine change and its exact multiplication defect -/
namespace RKResearch.Certified.Graded
open Reverse

noncomputable section
variable {K ι : Type*} [Field K]

/-- Replace only the read at d by its affine interpolation/extrapolation
from a and d. The original physical labeling is retained. -/
def affineCoordinateMix (a d : ι) (μ : K) : (ι → K) →ₗ[K] (ι → K) := by
  classical
  exact {
    toFun := fun u i=>if i=d then u a+μ*(u d-u a) else u i
    map_add' := by
      intro u v
      funext i
      by_cases e : i=d
      · simp only [e,ite_true,Pi.add_apply]
        ring
      · simp only [e,ite_false,Pi.add_apply]
    map_smul' := by
      intro s u
      funext i
      by_cases e : i=d
      · simp only [e,ite_true,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring
      · simp only [e,ite_false,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] }

@[simp] theorem affineCoordinateMix_at (a d : ι) (μ : K) (u : ι → K) :
    affineCoordinateMix a d μ u d=u a+μ*(u d-u a) := by
  classical
  simp [affineCoordinateMix]

theorem affineCoordinateMix_off (a d : ι) (μ : K) (u : ι → K) {i : ι} (off : i≠d) :
    affineCoordinateMix a d μ u i=u i := by
  classical
  simp [affineCoordinateMix,off]

theorem affineCoordinateMix_one (a d : ι) (μ : K) :
    affineCoordinateMix a d μ (1 : ι → K)=1 := by
  funext i
  by_cases e : i=d
  · subst i
    simp only [affineCoordinateMix_at,Pi.one_apply,sub_self,mul_zero,add_zero]
  · exact affineCoordinateMix_off a d μ 1 e

/-- The exact defect on a product is a scalar multiple of a single
literal coordinate, with a product of the two original phase differences. -/
theorem affineCoordinateMix_mul_defect (a d : ι) (μ : K) (u v : ι → K) :
    (affineCoordinateMix a d μ u)*(affineCoordinateMix a d μ v)-
      affineCoordinateMix a d μ (u*v)=
      (μ*(μ-1)*(u d-u a)*(v d-v a)) • coordinate (K:=K) d := by
  classical
  funext i
  by_cases e : i=d
  · subst i
    simp only [Pi.sub_apply,Pi.mul_apply,affineCoordinateMix_at,Pi.smul_apply,smul_eq_mul]
    have h : coordinate (K:=K) d d=1 := by simp [coordinate]
    rw [h,mul_one]
    ring
  · have h : coordinate (K:=K) d i=0 := by simp [coordinate,e]
    simp only [Pi.sub_apply,Pi.mul_apply,affineCoordinateMix_off a d μ _ e,
      Pi.smul_apply,smul_eq_mul,h,mul_zero,sub_self]

theorem affineCoordinateMix_mul_of_match (a d : ι) (μ : K) {u v : ι → K}
    (agree : u a=u d ∨ v a=v d) :
    (affineCoordinateMix a d μ u)*(affineCoordinateMix a d μ v)=
      affineCoordinateMix a d μ (u*v) := by
  apply sub_eq_zero.mp
  rw [affineCoordinateMix_mul_defect]
  rcases agree with h|h <;> simp only [h,sub_self,mul_zero,zero_mul,zero_smul]

private theorem affineCoordinateMix_comp_at (a d : ι) (ad : a≠d) (μ ν : K) (u : ι → K) :
    affineCoordinateMix a d μ (affineCoordinateMix a d ν u)=affineCoordinateMix a d (μ*ν) u := by
  funext i
  by_cases e : i=d
  · subst i
    simp only [affineCoordinateMix_at,affineCoordinateMix_off a d ν u ad]
    ring
  · simp only [affineCoordinateMix_off a d μ _ e,affineCoordinateMix_off a d ν _ e,
      affineCoordinateMix_off a d (μ*ν) _ e]

private theorem affineCoordinateMix_unit (a d : ι) (u : ι → K) :
    affineCoordinateMix a d 1 u=u := by
  funext i
  by_cases e : i=d
  · rw [e,affineCoordinateMix_at,one_mul]
    ring
  · exact affineCoordinateMix_off a d 1 _ e

/-- Invert the change by the reciprocal factor, not via an existence
argument about a matrix determinant. -/
@[no_expose] def affineCoordinateEquiv (a d : ι) (ad : a≠d) (μ : K) (nz : μ≠0) :
    (ι → K) ≃ₗ[K] (ι → K) where
  __ := affineCoordinateMix a d μ
  invFun := affineCoordinateMix a d μ⁻¹
  left_inv f := by
    change affineCoordinateMix a d μ⁻¹ (affineCoordinateMix a d μ f)=f
    rw [affineCoordinateMix_comp_at a d ad,inv_mul_cancel₀ nz,affineCoordinateMix_unit]
  right_inv f := by
    change affineCoordinateMix a d μ (affineCoordinateMix a d μ⁻¹ f)=f
    rw [affineCoordinateMix_comp_at a d ad,mul_inv_cancel₀ nz,affineCoordinateMix_unit]

theorem affineCoordinateMix_inverse_left (a d : ι) (ad : a≠d) (μ : K) (nz : μ≠0) (v : ι → K) :
    affineCoordinateMix a d μ⁻¹ (affineCoordinateMix a d μ v)=v := by
  rw [affineCoordinateMix_comp_at a d ad,inv_mul_cancel₀ nz,affineCoordinateMix_unit]

#print axioms affineCoordinateMix_mul_defect
#print axioms affineCoordinateMix_mul_of_match
#print axioms affineCoordinateEquiv

end
end RKResearch.Certified.Graded
