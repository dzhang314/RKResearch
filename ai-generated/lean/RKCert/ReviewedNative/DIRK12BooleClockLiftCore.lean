module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12BooleClockLiftCore

theorem actual_jacobian_units :
    ((0*8-11*6 : Int)%13=12) ∧
    ((7*3-4*8 : Int)%17=6) ∧
    ((0*6-4*5 : Int)%19=18) ∧
    ((16*0-19*1 : Int)%23=4) ∧
    ((135*33-65*93 : Int)%151=71) := by decide

variable {R : Type u} [Lean.Grind.CommRing R]

/-- The cleared two-coordinate Newton correction for a residual column
(u,v) and derivative columns (c,d), (e,f). -/
theorem two_coordinate_correction (c d e f u v : R) :
    c*(v*e-u*f)+e*(u*d-v*c) = -(c*f-d*e)*u ∧
    d*(v*e-u*f)+f*(u*d-v*c) = -(c*f-d*e)*v := by
  constructor <;> grind

#print axioms actual_jacobian_units
#print axioms two_coordinate_correction
end RKCert.ReviewedNative.DIRK12BooleClockLiftCore
