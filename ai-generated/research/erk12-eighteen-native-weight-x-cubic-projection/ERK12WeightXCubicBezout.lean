module
public import ERK12WeightXCubicScalarData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic


noncomputable section

variable {R : Type*} [CommRing R]

theorem weight_x_j5_j6_bezout (x : R) :
    j5 x*j5Bez x+j6 x*j6Bez x=(jacobiConst:R) := by
  simp only [j5,j6,j5Bez,j6Bez,jacobiConst]
  ring

/-- Exact integer Bézout, valid before choosing a coefficient field.
The kernel checks the polynomial identity, not just a sampled evaluation. -/
theorem weight_x_projected_bezout (x : R) :
    F30 x*fBez x+G20 x*gBez x=(projectedConst:R) := by
  simp only [F30,G20,fBez,gBez,projectedConst]
  ring

theorem weight_x_j5_of_pencil_root_ne_zero {K : Type*} [Field K] [CharZero K]
    {x τ : K} (root : (1716:K)⁻¹*j6 x+τ*j5 x=0) : j5 x≠0 := by
  intro gone
  rw [gone,mul_zero,add_zero] at root
  have six := (mul_eq_zero.mp root).resolve_left (inv_ne_zero (by norm_num))
  have b := weight_x_j5_j6_bezout x
  rw [gone,six,zero_mul,zero_mul,zero_add] at b
  exact (Nat.cast_ne_zero.mpr (by decide) : (jacobiConst:K)≠0) b.symm

theorem weight_x_projected_no_common_root {K : Type*} [Field K] [CharZero K] {x : K}
    (f : F30 x=0) (g : G20 x=0) : False := by
  have b := weight_x_projected_bezout x
  rw [f,g,zero_mul,zero_mul,zero_add] at b
  exact (Nat.cast_ne_zero.mpr (by decide) : (projectedConst:K)≠0) b.symm

#print axioms weight_x_projected_bezout
#print axioms weight_x_j5_of_pencil_root_ne_zero
#print axioms weight_x_projected_no_common_root

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
