module

public import Init

@[expose] public section

namespace RKCert.Research.SDIRKEightAsymmetricArithmeticFrontCore

variable {R : Type u} [Lean.Grind.CommRing R]

/-- The actual three front residuals are on an affine graph only at the
two guarded arithmetic gaps. This clears the tap denominator first. -/
theorem arithmetic_clear (u : R) :
    -(1+2*u-u^2)*(4*u^3-12*u^2+3*u+2) -
      (1+4*u-2*u^2)*(-2+u+4*u^2-u^3) = 2*u^2*(u-2)*(u-1)^2 := by
  grind

theorem guarded_linear_gap
    (zeroProduct : ∀ a b : R, a*b = 0 → a = 0 ∨ b = 0)
    (u : R) (hu : u ≠ 0) (h2 : (2:R) ≠ 0)
    (hAffine : -(1+2*u-u^2)*(4*u^3-12*u^2+3*u+2) =
      (1+4*u-2*u^2)*(-2+u+4*u^2-u^3)) :
    u = 1 ∨ u = 2 := by
  have hu2 : u^2 ≠ 0 := by
    intro h
    have h' : u*u = 0 := by grind
    exact (zeroProduct u u h').elim hu hu
  have hL : 2*u^2 ≠ 0 := by
    intro h
    exact (zeroProduct 2 (u^2) h).elim h2 hu2
  have h : (2*u^2)*((u-2)*(u-1)^2) = 0 := by
    have h' := arithmetic_clear u
    rw [hAffine] at h'
    grind
  rcases zeroProduct (u-2) ((u-1)^2) ((zeroProduct _ _ h).resolve_left hL) with he | he
  · right; grind
  · left
    have he' : (u-1)*(u-1) = 0 := by grind
    rcases zeroProduct (u-1) (u-1) he' with ht | ht <;> grind

#print axioms arithmetic_clear
#print axioms guarded_linear_gap
end RKCert.Research.SDIRKEightAsymmetricArithmeticFrontCore
