module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A two-site realization of the three moment reads. The same
physical clocks survive arbitrary common field-linear basis changes,
including swaps and singular changes. No abstract cross-ratio
invariance is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

structure SitePair (R : Type*) where
  lo : R
  hi : R

variable {R : Type*} [CommRing R]

def SitePair.comb (a : R) (p : SitePair R) (b : R) (q : SitePair R) : SitePair R :=
  ⟨a*p.lo+b*q.lo,a*p.hi+b*q.hi⟩

structure PaidEntry (x c4 c5 edge : R) (l r : Head4 R) (e s : SitePair R) : Prop where
  mass : (readPair l r).m=s.lo*e.lo+s.hi*e.hi
  clock : (readPair l r).c=s.lo*(c4*e.lo)+s.hi*(c5*e.hi)
  strict : strictSlot x (readPair l r)=s.hi*(edge*e.lo)

structure PaidPencil (x c4 c5 edge : R) (l0 l1 r0 r1 : Head4 R)
    (e0 e1 s0 s1 : SitePair R) : Prop where
  e00 : PaidEntry x c4 c5 edge l0 r0 e0 s0
  e01 : PaidEntry x c4 c5 edge l1 r0 e1 s0
  e10 : PaidEntry x c4 c5 edge l0 r1 e0 s1
  e11 : PaidEntry x c4 c5 edge l1 r1 e1 s1

theorem paid_left_comb {x c4 c5 edge : R} {l1 l2 r : Head4 R}
    {e1 e2 s : SitePair R}
    (p : PaidEntry x c4 c5 edge l1 r e1 s)
    (q : PaidEntry x c4 c5 edge l2 r e2 s) (a b : R) :
    PaidEntry x c4 c5 edge (Head4.comb a l1 b l2) r (SitePair.comb a e1 b e2) s := by
  constructor
  · rw [read_left_comb]
    simp only [Read3.comb,SitePair.comb,p.mass,q.mass]
    ring
  · rw [read_left_comb]
    simp only [Read3.comb,SitePair.comb,p.clock,q.clock]
    ring
  · rw [read_left_comb]
    have hp:=p.strict
    have hq:=q.strict
    unfold strictSlot at hp hq
    simp only [strictSlot,Read3.comb,SitePair.comb]
    linear_combination a*hp+b*hq

theorem paid_right_comb {x c4 c5 edge : R} {l r1 r2 : Head4 R}
    {e s1 s2 : SitePair R}
    (p : PaidEntry x c4 c5 edge l r1 e s1)
    (q : PaidEntry x c4 c5 edge l r2 e s2) (a b : R) :
    PaidEntry x c4 c5 edge l (Head4.comb a r1 b r2) e (SitePair.comb a s1 b s2) := by
  constructor
  · rw [read_right_comb]
    simp only [Read3.comb,SitePair.comb,p.mass,q.mass]
    ring
  · rw [read_right_comb]
    simp only [Read3.comb,SitePair.comb,p.clock,q.clock]
    ring
  · rw [read_right_comb]
    have hp:=p.strict
    have hq:=q.strict
    unfold strictSlot at hp hq
    simp only [strictSlot,Read3.comb,SitePair.comb]
    linear_combination a*hp+b*hq

theorem pencil_left_rebase {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    {e0 e1 s0 s1 : SitePair R}
    (p : PaidPencil x c4 c5 edge l0 l1 r0 r1 e0 e1 s0 s1)
    (a b c d : R) :
    PaidPencil x c4 c5 edge (Head4.comb a l0 b l1) (Head4.comb c l0 d l1)
      r0 r1 (SitePair.comb a e0 b e1) (SitePair.comb c e0 d e1) s0 s1 :=
  ⟨paid_left_comb p.e00 p.e01 a b,paid_left_comb p.e00 p.e01 c d,
    paid_left_comb p.e10 p.e11 a b,paid_left_comb p.e10 p.e11 c d⟩

theorem pencil_right_rebase {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    {e0 e1 s0 s1 : SitePair R}
    (p : PaidPencil x c4 c5 edge l0 l1 r0 r1 e0 e1 s0 s1)
    (a b c d : R) :
    PaidPencil x c4 c5 edge l0 l1 (Head4.comb a r0 b r1) (Head4.comb c r0 d r1)
      e0 e1 (SitePair.comb a s0 b s1) (SitePair.comb c s0 d s1) :=
  ⟨paid_right_comb p.e00 p.e10 a b,paid_right_comb p.e01 p.e11 a b,
    paid_right_comb p.e00 p.e10 c d,paid_right_comb p.e01 p.e11 c d⟩

/-- The divided second equation uses precisely the nonzero reciprocal
x. The other two equations require no cancellation at all. -/
theorem paid_pencil_zero [IsDomain R] {x c4 c5 edge : R}
    {l0 l1 r0 r1 : Head4 R} {e0 e1 s0 s1 : SitePair R}
    (p : PaidPencil x c4 c5 edge l0 l1 r0 r1 e0 e1 s0 s1) (nx : x≠0) :
    zRead x l0 l1 r0 r1=Vec3.zero := by
  have h0 : (zRead x l0 l1 r0 r1).u=0 := by
    simp only [zRead,zSlots]
    rw [p.e00.strict,p.e11.strict,p.e01.strict,p.e10.strict]
    ring
  have hm :
      (readPair l0 r0).m*strictSlot x (readPair l1 r1)+
      strictSlot x (readPair l0 r0)*(readPair l1 r1).m-
      (readPair l1 r0).m*strictSlot x (readPair l0 r1)-
      strictSlot x (readPair l1 r0)*(readPair l0 r1).m=0 := by
    rw [p.e00.mass,p.e11.mass,p.e01.mass,p.e10.mass,
      p.e00.strict,p.e11.strict,p.e01.strict,p.e10.strict]
    ring
  have h2 : (zRead x l0 l1 r0 r1).w=0 := by
    simp only [zRead,zSlots]
    rw [p.e00.clock,p.e11.clock,p.e01.clock,p.e10.clock,
      p.e00.strict,p.e11.strict,p.e01.strict,p.e10.strict]
    ring
  have h:=mixed_mass_divided x (readPair l0 r0) (readPair l1 r0)
    (readPair l0 r1) (readPair l1 r1)
  change _+2*(zRead x l0 l1 r0 r1).u=x*(zRead x l0 l1 r0 r1).v at h
  rw [hm,h0,mul_zero,add_zero] at h
  have h1 : (zRead x l0 l1 r0 r1).v=0 :=
    (mul_eq_zero.mp h.symm).resolve_left nx
  exact Vec3.eq_fields h0 h1 h2

/-- A front cross read holds for either chosen left leg after any
common basis change; the corresponding rear cross holds for either
chosen right leg. -/
theorem paid_front_cross {x c4 c5 edge : R} {l r0 r1 : Head4 R}
    {e s0 s1 : SitePair R}
    (p : PaidEntry x c4 c5 edge l r0 e s0)
    (q : PaidEntry x c4 c5 edge l r1 e s1) :
    strictSlot x (readPair l r0)*(readPair l r1).c-
      strictSlot x (readPair l r1)*(readPair l r0).c=
    c4*(strictSlot x (readPair l r0)*(readPair l r1).m-
      strictSlot x (readPair l r1)*(readPair l r0).m) := by
  rw [p.strict,q.strict,p.clock,q.clock,p.mass,q.mass]
  ring

theorem paid_rear_cross {x c4 c5 edge : R} {l0 l1 r : Head4 R}
    {e0 e1 s : SitePair R}
    (p : PaidEntry x c4 c5 edge l0 r e0 s)
    (q : PaidEntry x c4 c5 edge l1 r e1 s) :
    strictSlot x (readPair l0 r)*(readPair l1 r).c-
      strictSlot x (readPair l1 r)*(readPair l0 r).c=
    c5*(strictSlot x (readPair l0 r)*(readPair l1 r).m-
      strictSlot x (readPair l1 r)*(readPair l0 r).m) := by
  rw [p.strict,q.strict,p.clock,q.clock,p.mass,q.mass]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
