module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBorder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only three scalar cofactor readings of the zero border are needed
on the degree-eight factor. The doubled head clears 2t=w² exactly.
No generated multivariate coefficient array is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4 ZeroGuards

variable {R : Type*} [CommRing R]

def zeroGenericL (w : R) := 4+40*w+180*w^2+210*w^3

private def zgScale (k : R) (C : FourCols R) : FourCols R :=
  ⟨Vec3.scale k C.c0,Vec3.scale k C.c1,Vec3.scale k C.c2,Vec3.scale k C.c3⟩

private theorem zg_slot_scale (k x : R) (p q r s : Read3 R) :
    zSlots x (Read3.comb k p 0 p) (Read3.comb k q 0 q) r s=
      Vec3.scale k (zSlots x p q r s) := by
  apply Vec3.eq_fields
  all_goals simp only [zSlots,Read3.comb,strictSlot,Vec3.scale]
  all_goals ring

private theorem zg_column_scale (x k : R) (l0 ls le h rh rz : Head4 R) :
    zColumns x l0 ls le (Head4.comb k h 0 h) rh rz=
      zgScale k (zColumns x l0 ls le h rh rz) := by
  simp only [zColumns,zgScale,zRead,read_right_comb,zg_slot_scale]

private def zgDouble (a w : R) : FourCols R :=
  zColumns 0 e0 ⟨0,0,a,0⟩ e1 ⟨w^2,2*w,2,0⟩ ⟨0,0,w,2⟩ ⟨-1,0,0,0⟩

/-- The four short moment forms, each of degree at most three. These
are the same twelve scalar reads as the planar zero-border proof. -/
private def zgSmall (w : R) : FourCols R :=
  ⟨⟨-70-630*w-2520*w^2-2940*w^3,22+220*w+990*w^2+1260*w^3,
       52+520*w+2340*w^2+2940*w^3⟩,
   ⟨-210-1680*w-5880*w^2-6300*w^3,70+630*w+2520*w^2+2940*w^3,
       140+1260*w+5040*w^2+5880*w^3⟩,
   ⟨-5880-12600*w,2520+5880*w,5880+13440*w⟩,
   ⟨-12600-25200*w,5880+12600*w,11760+25200*w⟩⟩

private theorem zg_cols_eq {C D : FourCols R} (c0 : C.c0=D.c0) (c1 : C.c1=D.c1)
    (c2 : C.c2=D.c2) (c3 : C.c3=D.c3) : C=D := by
  cases C
  cases D
  simp_all

private theorem zg_double_small (a w : R) :
    zgDouble a w=zgScale 10752
      ⟨Vec3.scale a (zgSmall w).c0,(zgSmall w).c1,Vec3.scale a (zgSmall w).c2,(zgSmall w).c3⟩ := by
  apply zg_cols_eq
  all_goals apply Vec3.eq_fields
  all_goals norm_num [zgDouble,zgSmall,zgScale,Vec3.scale,zColumns,zRead,zSlots,strictSlot,
    readPair,Head4.eval,Head4.e0,Head4.e1,massMoment]
  all_goals ring

private theorem zg_double_actual (a t w : R) (fit : 2*t=w^2) :
    zgDouble a w=zgScale 2 (zeroBorderCols a t w) := by
  have h : Head4.comb (2:R) ⟨t,w,1,0⟩ 0 ⟨t,w,1,0⟩=⟨w^2,2*w,2,0⟩:=by
    simp [Head4.comb,fit]
  unfold zgDouble zeroBorderCols
  rw [←h,zg_column_scale]

private theorem zg_cofactors_double (a t w : R) (fit : 2*t=w^2) :
    let q:=cofactors (zeroBorderCols a t w)
    let r:=cofactors (zgDouble a w)
    r.k0=8*q.k0 ∧ r.k1=8*q.k1 ∧ r.k2=8*q.k2 := by
  rw [zg_double_actual a t w fit]
  simp only [cofactors,zgScale,det3,Vec3.scale]
  constructor
  · ring
  · constructor <;> ring

private theorem zg_doubled_reads (a w : R) :
    let q:=cofactors (zgDouble a w)
    q.k0=(10752:R)^3*296352000*a*(2*w+1)*(3*(w*(w+1))+1)*(5*(w*(w+1))+1) ∧
    840*(2*w+1)*q.k2= -2*zeroGenericL w*q.k0 ∧
    planeR w*q.k1-a*planeP w*q.k0= -(10752:R)^3*21168000*a^2*(2*w+1)*genericG (w*(w+1)) := by
  rw [zg_double_small]
  simp only [cofactors,zgScale,zgSmall,Vec3.scale,det3]
  constructor
  · ring
  · constructor
    · unfold zeroGenericL
      ring
    · unfold planeR planeP genericG
      ring

theorem zero_border_cofactor_reads (a t w : R) (fit : 2*t=w^2) :
    let q:=cofactors (zeroBorderCols a t w)
    8*q.k0=(10752:R)^3*296352000*a*(2*w+1)*(3*(w*(w+1))+1)*(5*(w*(w+1))+1) ∧
    840*(2*w+1)*(8*q.k2)= -2*zeroGenericL w*(8*q.k0) ∧
    planeR w*(8*q.k1)-a*planeP w*(8*q.k0)=
      -(10752:R)^3*21168000*a^2*(2*w+1)*genericG (w*(w+1)) := by
  obtain ⟨d0,d1,d2⟩:=zg_cofactors_double a t w fit
  obtain ⟨e0,e2,e1⟩:=zg_doubled_reads a w
  rw [d0] at e0
  rw [d0,d2] at e2
  rw [d0,d1] at e1
  exact ⟨e0,e2,e1⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
