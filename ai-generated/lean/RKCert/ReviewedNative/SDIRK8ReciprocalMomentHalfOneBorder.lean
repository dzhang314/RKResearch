module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact lowest reciprocal coefficients for the opposite-half and
opposite-one charts. All expressions use only the eight integral
factorial moments; no archive table is duplicated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def halfBorderCols (a w : R) : FourCols R :=
  zColumns 0 e0 ⟨0,0,a,0⟩ e1 e0 ⟨0,0,-6*w,6⟩ e1

theorem half_border_segre (a w : R) :
    (4213820620800000:R)*segre (cofactors (halfBorderCols a w))=
      -(40320:R)^12*a^3*(2*w-1)*((56*w-28)^2+3) := by
  norm_num [halfBorderCols,zColumns,zRead,zSlots,strictSlot,readPair,
    Head4.eval,Head4.e0,Head4.e1,massMoment,segre,cofactors,det3]
  ring

def oneBorderCols (a w : R) : FourCols R :=
  zColumns 0 e0 ⟨0,0,a,0⟩ e1 ⟨w,1,0,0⟩ e2 ⟨-1,0,0,0⟩

theorem one_border_segre (a w : R) :
    (2880:R)^6*segre (cofactors (oneBorderCols a w))=
      (16:R)^2*120*(40320:R)^12*a^3*(2*w+1)*((8*w+4)^2-5) := by
  norm_num [oneBorderCols,zColumns,zRead,zSlots,strictSlot,readPair,
    Head4.eval,Head4.e0,Head4.e1,Head4.e2,massMoment,segre,cofactors,det3]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
