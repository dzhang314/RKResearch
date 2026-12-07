module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPlanar
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGuards
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Lowest reciprocal coefficient of the opposite-zero chart. The
right alternative is exactly the doubled one in the physical
chart basis. Doubling the first right head clears the remaining
denominator without dividing in the ambient ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

private def scaleColumns (k : R) (C : FourCols R) : FourCols R :=
  ⟨Vec3.scale k C.c0,Vec3.scale k C.c1,Vec3.scale k C.c2,Vec3.scale k C.c3⟩

private theorem det3_scale_all (k : R) (a b c : Vec3 R) :
    det3 (Vec3.scale k a) (Vec3.scale k b) (Vec3.scale k c)=k^3*det3 a b c := by
  unfold det3 Vec3.scale
  ring

private theorem segre_all_scale (k : R) (C : FourCols R) :
    segre (cofactors (scaleColumns k C))=k^6*segre (cofactors C) := by
  simp only [cofactors,scaleColumns,det3_scale_all,segre]
  ring

private theorem zSlots_base_scale (x k : R) (p q r s : Read3 R) :
    zSlots x (Read3.comb k p 0 p) (Read3.comb k q 0 q) r s=
      Vec3.scale k (zSlots x p q r s) := by
  apply Vec3.eq_fields
  all_goals
    simp only [zSlots,Read3.comb,strictSlot,Vec3.scale]
    ring

private theorem zColumns_right_base_scale (x k : R) (l0 ls le r0 rh rz : Head4 R) :
    zColumns x l0 ls le (Head4.comb k r0 0 r0) rh rz=
      scaleColumns k (zColumns x l0 ls le r0 rh rz) := by
  simp only [zColumns,scaleColumns,zRead,read_right_comb,zSlots_base_scale]

private theorem columns_eq {C D : FourCols R}
    (c0 : C.c0=D.c0) (c1 : C.c1=D.c1) (c2 : C.c2=D.c2) (c3 : C.c3=D.c3) : C=D := by
  cases C
  cases D
  simp_all

def zeroBorderCols (a t w : R) : FourCols R :=
  zColumns 0 e0 ⟨0,0,a,0⟩ e1 ⟨t,w,1,0⟩ ⟨0,0,w,2⟩ ⟨-1,0,0,0⟩

private def zeroDoubledBorderCols (a w : R) : FourCols R :=
  zColumns 0 e0 ⟨0,0,a,0⟩ e1 ⟨w^2,2*w,2,0⟩ ⟨0,0,w,2⟩ ⟨-1,0,0,0⟩

/-- All four read columns share the integer factor 10752; the left
star contributes the separate a in columns zero and two. -/
private def zeroSmallCols (w : R) : FourCols R :=
  ⟨⟨-70-630*w-2520*w^2-2940*w^3,22+220*w+990*w^2+1260*w^3,
       52+520*w+2340*w^2+2940*w^3⟩,
   ⟨-210-1680*w-5880*w^2-6300*w^3,70+630*w+2520*w^2+2940*w^3,
       140+1260*w+5040*w^2+5880*w^3⟩,
   ⟨-5880-12600*w,2520+5880*w,5880+13440*w⟩,
   ⟨-12600-25200*w,5880+12600*w,11760+25200*w⟩⟩

private theorem zero_doubled_cols (a w : R) :
    zeroDoubledBorderCols a w=scaleColumns 10752
      ⟨Vec3.scale a (zeroSmallCols w).c0,(zeroSmallCols w).c1,
        Vec3.scale a (zeroSmallCols w).c2,(zeroSmallCols w).c3⟩ := by
  apply columns_eq
  all_goals apply Vec3.eq_fields
  all_goals norm_num [zeroDoubledBorderCols,zeroSmallCols,scaleColumns,Vec3.scale,
    zColumns,zRead,zSlots,strictSlot,readPair,Head4.eval,Head4.e0,Head4.e1,massMoment]
  all_goals ring

private theorem zero_small_segre (w : R) :
    segre (cofactors (zeroSmallCols w))=
      (995742720000:R)*(3*(w*(w+1))+1)*(5*(w*(w+1))+1)*
        ZeroGuards.genericG (w*(w+1)) := by
  let C:=zeroSmallCols w
  let D:=Vec3.add (Vec3.scale (transverse C.c2) C.c0)
    (Vec3.scale (-transverse C.c0) C.c2)
  let E:=Vec3.add (Vec3.scale (transverse C.c2) C.c1)
    (Vec3.scale (-transverse C.c0) C.c3)
  have hb : C.c1.w=2*C.c1.v:=by
    dsimp only [C,zeroSmallCols]
    ring
  have hd : C.c3.w=2*C.c3.v:=by
    dsimp only [C,zeroSmallCols]
    ring
  have hbd : planeDet C.c1 C.c3=-(352800:R)*(3*(w*(w+1))+1)*(5*(w*(w+1))+1):=by
    dsimp only [C,zeroSmallCols,planeDet]
    ring
  have hde : planeDet D E=-(1680:R)^2*
      ((ZeroGuards.planeP w)^2+ZeroGuards.planeQ w*ZeroGuards.planeR w):=by
    dsimp only [D,E,C,zeroSmallCols,planeDet,transverse,Vec3.add,Vec3.scale,
      ZeroGuards.planeP,ZeroGuards.planeQ,ZeroGuards.planeR]
    ring
  change segre (cofactors ⟨C.c0,C.c1,C.c2,C.c3⟩)=_
  calc
    _=planeDet C.c1 C.c3*planeDet D E:=planar_segre C.c0 C.c1 C.c2 C.c3 hb hd
    _=_:=by
      rw [hbd,hde,ZeroGuards.plane_symmetric_G]
      ring

private theorem zero_doubled_segre (a w : R) :
    segre (cofactors (zeroDoubledBorderCols a w))=
      (10752:R)^6*a^3*995742720000*(3*(w*(w+1))+1)*(5*(w*(w+1))+1)*
        ZeroGuards.genericG (w*(w+1)) := by
  rw [zero_doubled_cols,segre_all_scale,segre_left_scale,zero_small_segre]
  ring

/-- The exact center relation is 2t=w². No division by 2 or by a
cofactor is used. In characteristic 1031 the common scalar on either
side is nonzero; this identity covers every residue-field extension. -/
theorem zero_border_segre (a t w : R) (relation : 2*t=w^2) :
    (2:R)^6*segre (cofactors (zeroBorderCols a t w))=
      (10752:R)^6*a^3*995742720000*(3*(w*(w+1))+1)*(5*(w*(w+1))+1)*
        ZeroGuards.genericG (w*(w+1)) := by
  have hb : Head4.comb (2:R) ⟨t,w,1,0⟩ 0 ⟨t,w,1,0⟩=⟨w^2,2*w,2,0⟩:=by
    simp [Head4.comb,relation]
  have st : zeroDoubledBorderCols a w=scaleColumns 2 (zeroBorderCols a t w):=by
    unfold zeroDoubledBorderCols zeroBorderCols
    rw [←hb,zColumns_right_base_scale]
  calc
    _=segre (cofactors (scaleColumns 2 (zeroBorderCols a t w))):=
      (segre_all_scale 2 (zeroBorderCols a t w)).symm
    _=segre (cofactors (zeroDoubledBorderCols a w)):=by rw [st]
    _=_:=zero_doubled_segre a w

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
