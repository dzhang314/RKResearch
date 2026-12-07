module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The twelve distinct constant alternating moment vectors used
on the three reciprocal charts. Cross-multiplied over any commutative
ring, so no characteristic or valuation hypothesis is hidden. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

open Head4
variable {R : Type*} [CommRing R]

theorem moment_1_0_1 :
    Vec3.scale (24:R) (zRead (0:R) e0 e1 e0 e1)=
      Vec3.scale ((40320:R)^2) ⟨-2,1,2⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e1]

theorem moment_2_0_1 :
    Vec3.scale (360:R) (zRead (0:R) e0 e2 e0 e1)=
      Vec3.scale ((40320:R)^2) ⟨-15,7,16⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e2,Head4.e1]

theorem moment_1_0_2 :
    Vec3.scale (360:R) (zRead (0:R) e0 e1 e0 e2)=
      Vec3.scale ((40320:R)^2) ⟨-15,7,14⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e1,Head4.e2]

theorem moment_1_0_3 :
    Vec3.scale (720:R) (zRead (0:R) e0 e1 e0 e3)=
      Vec3.scale ((40320:R)^2) ⟨-9,4,8⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e1,Head4.e3]

theorem moment_2_0_2 :
    Vec3.scale (360:R) (zRead (0:R) e0 e2 e0 e2)=
      Vec3.scale ((40320:R)^2) ⟨-7,3,7⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e2]

theorem moment_2_0_3 :
    Vec3.scale (40320:R) (zRead (0:R) e0 e2 e0 e3)=
      Vec3.scale ((40320:R)^2) ⟨-224,90,214⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e2,Head4.e3]

theorem moment_1_1_2 :
    Vec3.scale (720:R) (zRead (0:R) e0 e1 e1 e2)=
      Vec3.scale ((40320:R)^2) ⟨-5,2,4⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e1,Head4.e2]

theorem moment_2_1_2 :
    Vec3.scale (2880:R) (zRead (0:R) e0 e2 e1 e2)=
      Vec3.scale ((40320:R)^2) ⟨-8,3,7⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e2,Head4.e1]

theorem moment_1_1_3 :
    Vec3.scale (2880:R) (zRead (0:R) e0 e1 e1 e3)=
      Vec3.scale ((40320:R)^2) ⟨-8,3,6⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e1,Head4.e3]

theorem moment_2_1_3 :
    Vec3.scale (60480:R) (zRead (0:R) e0 e2 e1 e3)=
      Vec3.scale ((40320:R)^2) ⟨-63,22,52⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e2,Head4.e1,Head4.e3]

theorem moment_1_2_3 :
    Vec3.scale (8640:R) (zRead (0:R) e0 e1 e2 e3)=
      Vec3.scale ((40320:R)^2) ⟨-3,1,2⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e1,Head4.e2,Head4.e3]

theorem moment_2_2_3 :
    Vec3.scale (302400:R) (zRead (0:R) e0 e2 e2 e3)=
      Vec3.scale ((40320:R)^2) ⟨-35,11,26⟩ := by
  apply Vec3.eq_fields
  all_goals norm_num [Vec3.scale,zRead,zSlots,strictSlot,readPair,Head4.eval,
    massMoment,Head4.e0,Head4.e2,Head4.e3]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
