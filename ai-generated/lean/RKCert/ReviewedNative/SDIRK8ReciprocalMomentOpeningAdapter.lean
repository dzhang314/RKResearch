module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPhysicalPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRealized
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual common scaling of the two physical head pairs and their reflected fourth-clock shifts. The generic head and realized-pencil lemmas are imported from stock-only modules. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

theorem regular_left_base (x u a k : R) :
    Head4.comb (-k) (regularLeft x u a false) 0 (regularLeft x u a true)=
      positiveBase x (scaleHead k (signedHead x u)) := by
  apply Head4.eq_fields
  all_goals
    simp only [regularLeft,regularOption,IntegralWord.affine,leftStep,hopHead,
      leftClockHead,Head4.comb,Head4.shift,positiveBase,scaleHead]
    ring

theorem regular_left_shift (x u a k : R) :
    Head4.comb (-(k*a)) (regularLeft x u a false) k (regularLeft x u a true)=
      leftShift (x*a) (scaleHead k (signedHead x u)) := by
  apply Head4.eq_fields
  all_goals
    simp only [regularLeft,regularOption,IntegralWord.affine,leftStep,hopHead,
      leftClockHead,Head4.comb,Head4.shift,leftShift,scaleHead]
    ring

theorem regular_right_base (x v d k : R) :
    Head4.comb (-k) (regularRight x v d false) 0 (regularRight x v d true)=
      positiveBase x (scaleHead k (signedHead x v)) := by
  apply Head4.eq_fields
  all_goals
    simp only [regularRight,regularOption,IntegralWord.affine,rightStep,hopHead,
      rightClockHead,Head4.comb,Head4.shift,positiveBase,scaleHead]
    ring

theorem regular_right_shift (x v d k : R) :
    Head4.comb (-(k*(1-d))) (regularRight x v d false) (-k) (regularRight x v d true)=
      rightShift (x*(1-d)) (scaleHead k (signedHead x v)) := by
  apply Head4.eq_fields
  all_goals
    simp only [regularRight,regularOption,IntegralWord.affine,rightStep,hopHead,
      rightClockHead,Head4.comb,Head4.shift,rightShift,scaleHead]
    ring

open GradedPathHeight ShiftedWords

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Any common scalar normalization of either head is permitted.
The two shifts and both middle clocks remain the original ones. -/
theorem actual_shifted_moment_pencil (F : Frame A b g) (o : HasOrder 8 A b) (ends : F.Ends)
    (x u v kl kr : K) (hx : x*g=1) (ht : g*u=F.t) (hv : g*v=F.u) :
    let l:=scaleHead kl (signedHead x u)
    let r:=scaleHead kr (signedHead x v)
    Realized x (nodes A (F.spine.node 4)) (nodes A (F.spine.node 5)) (physicalEdge F x)
      (positiveBase x l) (leftShift (x*nodes A (F.spine.node 3)) l)
      (positiveBase x r) (rightShift (x*(1-nodes A (F.spine.node 6))) r) := by
  let a:=nodes A (F.spine.node 3)
  let d:=nodes A (F.spine.node 6)
  have p:=actual_regular_moment_pencil F o ends x u v hx ht hv
  have lp:=pencil_left_rebase p (-kl) 0 (-(kl*a)) kl
  have rp:=pencil_right_rebase lp (-kr) 0 (-(kr*(1-d))) (-kr)
  rw [regular_left_base,regular_left_shift,regular_right_base,regular_right_shift] at rp
  exact ⟨_,_,_,_,rp⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
