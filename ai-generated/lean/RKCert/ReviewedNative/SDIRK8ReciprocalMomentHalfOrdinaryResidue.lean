module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryRows
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryNodal
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartResidue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! At the half-center leading residue the two ordinary row brackets
are the simple linear and cubic expressions. No large polynomial
certificate, denominator table, or choice of residue root is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [Field R]

private theorem two_live (hp : (1031:R)=0) : (2:R)≠0 := by
  have e : (2:R)*516=1+1031:=by norm_num
  intro z
  rw [z,zero_mul,hp,add_zero] at e
  exact zero_ne_one e

private theorem three_live (hp : (1031:R)=0) : (3:R)≠0 := by
  have e : (3:R)*344=1+1031:=by norm_num
  intro z
  rw [z,zero_mul,hp,add_zero] at e
  exact zero_ne_one e

theorem half_rear_bracket_values (v a C : R) (two : (2:R)≠0) (center : 2*v=1) :
    8*momentBE v 1 (-a) (-C) (C*(a+1))= -3*C*(13*a+6) ∧
    8*momentZE v 1 (-a) (-C) (C*(a+1))= -21*C*a^3 := by
  have veq : v=(2:R)⁻¹:=mul_left_cancel₀ two (center.trans (mul_inv_cancel₀ two).symm)
  rw [veq]
  constructor
  · simp only [momentBE,momentRearD,momentBeta,momentFeed,momentS1,momentS2]
    field_simp [two] <;> ring
  · simp only [momentZE,momentRearT,momentRearP,momentBeta,momentFeed,momentS0,momentS1,momentS2]
    field_simp [two] <;> ring

theorem half_ordinary_row_scale (u v a C : R) (hp : (1031:R)=0) (center : 2*v=1) :
    Vec3.scale 8 (ordinaryMomentRow 0 u v a (-C) (C*(a+1)))=
      Vec3.scale (-3*C) (halfResidueRow u a) := by
  obtain ⟨B,Z⟩:=half_rear_bracket_values v a C (two_live hp) center
  apply Vec3.eq_fields
  · simp only [Vec3.scale,ordinaryMomentRow,halfResidueRow,zero_sub]
    linear_combination (ordinaryForwardPoly u a)*B
  · simp only [Vec3.scale,ordinaryMomentRow,halfResidueRow,zero_sub]
    linear_combination (2+4*u)*Z
  · simp only [Vec3.scale,ordinaryMomentRow,halfResidueRow,zero_sub]
    linear_combination (2+4*u)*(-a)*Z

theorem half_ordinary_leading_scale_ne (v : R) (as : List R)
    (hp : (1031:R)=0) (center : 2*v=1) (prod : (as.map fun a=> -a).prod≠0) :
    ordinaryLeadingScale v as≠0 := by
  have nv : v≠0:=by
    intro z
    rw [z,mul_zero] at center
    exact zero_ne_one center
  have n1 : v-1≠0:=by
    intro z
    have e : v=1:=sub_eq_zero.mp z
    rw [e,mul_one] at center
    have bad : (1:R)=0:=by linear_combination center
    exact one_ne_zero bad
  unfold ordinaryLeadingScale
  rw [signedHead_zero_mass]
  exact mul_ne_zero (neg_ne_zero.mpr prod)
    (mul_ne_zero (residue_mass_ne hp) (mul_ne_zero (mul_ne_zero (two_live hp) (pow_ne_zero 2 nv)) n1))

/-- The actual first three residue rows cannot be dependent once
their common nonzero row factors and literal clock residues are paid. -/
theorem half_ordinary_rows_ne (u v k C0 C1 C2 : R)
    (hp : (1031:R)=0) (orientation : u=559) (center : 2*v=1)
    (third : k=1 ∨ k=2) (n0 : C0≠0) (n1 : C1≠0) (n2 : C2≠0) :
    det3 (ordinaryMomentRow 0 u v (1+u) (-C0) (C0*(1+u+1)))
      (ordinaryMomentRow 0 u v (1+2*u) (-C1) (C1*(1+2*u+1)))
      (ordinaryMomentRow 0 u v k (-C2) (C2*(k+1)))≠0 := by
  intro van
  have r0:=half_ordinary_row_scale u v (1+u) C0 hp center
  have r1:=half_ordinary_row_scale u v (1+2*u) C1 hp center
  have r2:=half_ordinary_row_scale u v k C2 hp center
  have e : det3 (Vec3.scale (-3*C0) (halfResidueRow u (1+u)))
      (Vec3.scale (-3*C1) (halfResidueRow u (1+2*u)))
      (Vec3.scale (-3*C2) (halfResidueRow u k))=0:=by
    rw [←r0,←r1,←r2,det3_scale_rows,van,mul_zero]
  have n3 := neg_ne_zero.mpr (three_live hp)
  exact half_scaled_residue_det_ne hp u k (-3*C0) (-3*C1) (-3*C2) orientation third
    (mul_ne_zero n3 n0) (mul_ne_zero n3 n1) (mul_ne_zero n3 n2) e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
