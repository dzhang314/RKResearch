module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! The generic rank-one middle cancellation. Both row and column
pivot operations remove only a paid multiple of the base leg, so
all three finite gates stay unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

theorem strictSlot_comb (x a b : R) (p q : Read3 R) :
    strictSlot x (Read3.comb a p b q)=a*strictSlot x p+b*strictSlot x q := by
  unfold strictSlot Read3.comb
  ring

theorem zRead_remove_left (x lam : R) (l0 l1 r0 r1 : Head4 R) :
    zRead x l0 (Head4.comb 1 l1 (-lam) l0) r0 r1=zRead x l0 l1 r0 r1 := by
  rw [zRead_left_comb,zRead_left_duplicate]
  apply Vec3.eq_fields
  all_goals simp [Vec3.add,Vec3.scale,Vec3.zero]

theorem zRead_remove_right (x k : R) (l0 l1 r0 r1 : Head4 R) :
    zRead x l0 l1 r0 (Head4.comb 1 r1 (-k) r0)=zRead x l0 l1 r0 r1 := by
  rw [zRead_right_comb,zRead_right_duplicate]
  apply Vec3.eq_fields
  all_goals simp [Vec3.add,Vec3.scale,Vec3.zero]

/-- With a nonzero first strict entry, subtract the two fitted
pivot multiples. The remaining bottom-right I,E,C entries vanish
exactly and the remaining top-right I entry is x times E. -/
theorem rank_one_pivot_eliminate [IsDomain R] (x lam k : R)
    (l0 l1 r0 r1 : Head4 R) (nx : x≠0)
    (gate : zRead x l0 l1 r0 r1=Vec3.zero)
    (pivot : strictSlot x (readPair l0 r0)≠0)
    (left_fit : strictSlot x (readPair l1 r0)=lam*strictSlot x (readPair l0 r0))
    (right_fit : strictSlot x (readPair l0 r1)=k*strictSlot x (readPair l0 r0)) :
    let L:=Head4.comb 1 l1 (-lam) l0
    let Q:=Head4.comb 1 r1 (-k) r0
    strictSlot x (readPair L r0)=0 ∧ strictSlot x (readPair l0 Q)=0 ∧
      strictSlot x (readPair L Q)=0 ∧
      (readPair L Q).m=0 ∧ (readPair L Q).n=0 ∧ (readPair L Q).c=0 ∧
      (readPair l0 Q).m=x*(readPair l0 Q).n := by
  let L:=Head4.comb 1 l1 (-lam) l0
  let Q:=Head4.comb 1 r1 (-k) r0
  let p:=readPair l0 r0
  let q:=readPair L r0
  let r:=readPair l0 Q
  let s:=readPair L Q
  have vanish : zRead x l0 L r0 Q=Vec3.zero:=by
    unfold L Q
    rw [zRead_remove_left,zRead_remove_right,gate]
  have zl : strictSlot x q=0:=by
    unfold q L
    rw [read_left_comb,strictSlot_comb,left_fit]
    ring
  have zr : strictSlot x r=0:=by
    unfold r Q
    rw [read_right_comb,strictSlot_comb,right_fit]
    ring
  have uz : (zSlots x p q r s).u=0:=congrArg Vec3.u vanish
  have vz : (zSlots x p q r s).v=0:=congrArg Vec3.v vanish
  have wz : (zSlots x p q r s).w=0:=congrArg Vec3.w vanish
  have det : strictSlot x p*strictSlot x s=0:=by
    simpa [zSlots,zl,zr] using uz
  have zs : strictSlot x s=0:=(mul_eq_zero.mp det).resolve_left pivot
  have mprod : strictSlot x p*s.m=0:=by
    simpa [zs,zl,zr,uz,vz] using mixed_mass_divided x p q r s
  have mz : s.m=0:=(mul_eq_zero.mp mprod).resolve_left pivot
  have cprod : strictSlot x p*s.c=0:=by
    simpa [zSlots,zs,zl,zr] using wz
  have cz : s.c=0:=(mul_eq_zero.mp cprod).resolve_left pivot
  have nprod : x*s.n=0:=by simpa [strictSlot,mz] using zs
  have nz : s.n=0:=(mul_eq_zero.mp nprod).resolve_left nx
  have base : r.m=x*r.n:=(sub_eq_zero.mp zr).symm
  exact ⟨zl,zr,zs,mz,nz,cz,base⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
