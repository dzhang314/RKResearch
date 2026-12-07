module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentTwoSite
import Mathlib.Tactic.Ring

@[expose] public section

/-! The existentially realized paid two-site pencil; arbitrary common changes of the two supported left or right legs preserve the original clocks and strict operator. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def Realized (x c4 c5 edge : R) (l0 l1 r0 r1 : Head4 R) : Prop :=
  ∃ e0 e1 s0 s1 : SitePair R,PaidPencil x c4 c5 edge l0 l1 r0 r1 e0 e1 s0 s1

theorem realized_left_rebase {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) (a b c d : R) :
    Realized x c4 c5 edge (Head4.comb a l0 b l1) (Head4.comb c l0 d l1) r0 r1 := by
  obtain ⟨e0,e1,s0,s1,h⟩:=p
  exact ⟨_,_,_,_,pencil_left_rebase h a b c d⟩

theorem realized_right_rebase {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) (a b c d : R) :
    Realized x c4 c5 edge l0 l1 (Head4.comb a r0 b r1) (Head4.comb c r0 d r1) := by
  obtain ⟨e0,e1,s0,s1,h⟩:=p
  exact ⟨_,_,_,_,pencil_right_rebase h a b c d⟩

theorem realized_zero [IsDomain R] {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) (nx : x≠0) :
    zRead x l0 l1 r0 r1=Vec3.zero := by
  obtain ⟨e0,e1,s0,s1,h⟩:=p
  exact paid_pencil_zero h nx

theorem realized_clocks {x c4 c5 edge : R} {l0 l1 r0 r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1) :
    (strictSlot x (readPair l0 r0)*(readPair l0 r1).c-
      strictSlot x (readPair l0 r1)*(readPair l0 r0).c=
      c4*(strictSlot x (readPair l0 r0)*(readPair l0 r1).m-
      strictSlot x (readPair l0 r1)*(readPair l0 r0).m)) ∧
    (strictSlot x (readPair l0 r0)*(readPair l1 r0).c-
      strictSlot x (readPair l1 r0)*(readPair l0 r0).c=
      c5*(strictSlot x (readPair l0 r0)*(readPair l1 r0).m-
      strictSlot x (readPair l1 r0)*(readPair l0 r0).m)) := by
  obtain ⟨e0,e1,s0,s1,h⟩:=p
  exact ⟨paid_front_cross h.e00 h.e10,paid_rear_cross h.e00 h.e01⟩

/-- Remove any paid multiple of the right base before choosing
a divided alternative. The resulting pair still reads physical
middle clocks. -/
theorem realized_remove_right_base {x c4 c5 edge gamma : R}
    {l0 l1 r0 r1 rnew : Head4 R}
    (p : Realized x c4 c5 edge l0 l1 r0 r1)
    (eq : r1=Head4.comb 1 rnew gamma r0) :
    Realized x c4 c5 edge l0 l1 r0 rnew := by
  have h:=realized_right_rebase p 1 0 (-gamma) 1
  have e0 : Head4.comb 1 r0 0 r1=r0:=by
    apply Head4.eq_fields
    all_goals simp [Head4.comb]
  have e1 : Head4.comb (-gamma) r0 1 r1=rnew:=by
    rw [eq]
    apply Head4.eq_fields
    all_goals
      simp only [Head4.comb]
      ring
  rw [e0,e1] at h
  exact h

theorem realized_kernel [IsDomain R] {x c4 c5 edge beta lam nu gamma : R}
    {l0 ls le r0 rh rz r1 : Head4 R}
    (p : Realized x c4 c5 edge l0 (Head4.comb x ls beta le) r0 r1)
    (eq : r1=Head4.comb 1 (Head4.comb lam rh nu rz) gamma r0)
    (nx : x≠0) :
    Kernel (zColumns x l0 ls le r0 rh rz) (physicalKernel x beta lam nu) :=
  moment_kernel x beta lam nu l0 ls le r0 rh rz
    (realized_zero (realized_remove_right_base p eq) nx)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
