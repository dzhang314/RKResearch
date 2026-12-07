module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLedger
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The common generic infinity border, where the normalized right
base is z and its divided alternative is a multiple of E²z.
The identity is cross-multiplied over any commutative ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def genericBorderCols (a c : R) : FourCols R :=
  zColumns 0 e0 ⟨0,0,a,0⟩ e1 e0 ⟨0,0,c,0⟩ e1

theorem generic_border_segre (a c : R) :
    ((360:R)^5*24)*segre (cofactors (genericBorderCols a c))=
      (40320:R)^12*a^3*c^3 := by
  norm_num [genericBorderCols,zColumns,zRead,zSlots,strictSlot,readPair,
    Head4.eval,Head4.e0,Head4.e1,massMoment,segre,cofactors,det3]
  ring

theorem generic_border_ne [IsDomain R] (a c : R) (na : a≠0) (nc : c≠0)
    (mass : (40320:R)≠0) : segre (cofactors (genericBorderCols a c))≠0 := by
  intro van
  have h:=generic_border_segre a c
  rw [van,mul_zero] at h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 12 mass) (pow_ne_zero 3 na))
    (pow_ne_zero 3 nc) h.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
