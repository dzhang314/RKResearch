module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOneBorder
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! At every non-linear half-center root, the first cofactor is a
unit. These exact finite-moment identities read the other two ratios
and both physical middle clocks without needing either quadratic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

section Ring
variable {R : Type*} [CommRing R]

theorem half_border_cofactor_reads (a w : R) :
    let q:=cofactors (halfBorderCols a w)
    q.k0=8288160407995023360000*a*(1-2*w) ∧
    56*q.k1=8288160407995023360000*a^2*(56*w-27) ∧
    56*q.k2=(168*w-51)*q.k0 := by
  norm_num [halfBorderCols,zColumns,zRead,zSlots,strictSlot,readPair,
    Head4.eval,Head4.e0,Head4.e1,massMoment,cofactors,det3]
  constructor
  · ring
  · constructor <;> ring

theorem half_nonlinear_front_cross (r w : R) (fit : 56*r=168*w-51) :
    crossDen (readPair (e0:Head4 R) e0) (readPair e0 ⟨0,r,-6*w,6⟩)= -1451520 ∧
    crossNum 0 (readPair (e0:Head4 R) e0) (readPair e0 ⟨0,r,-6*w,6⟩)= -1451520 := by
  constructor
  · norm_num [crossDen,readPair,Head4.eval,Head4.e0,massMoment]
    linear_combination 2419200*fit
  · norm_num [crossNum,strictSlot,readPair,Head4.eval,Head4.e0,massMoment]
    linear_combination 2419200*fit

theorem half_nonlinear_rear_cross (a l : R) :
    crossDen (readPair (e0:Head4 R) e0) (readPair ⟨0,l,a,0⟩ e0)=67737600*(2*l+a) ∧
    crossNum 0 (readPair (e0:Head4 R) e0) (readPair ⟨0,l,a,0⟩ e0)= -(67737600*(2*l+a)) := by
  constructor
  · norm_num [crossDen,readPair,Head4.eval,Head4.e0,massMoment]
    ring
  · norm_num [crossNum,strictSlot,readPair,Head4.eval,Head4.e0,massMoment]
    ring

end Ring

variable {R : Type*} [Field R]

private theorem live_of_integer_identity (hp : (1031:R)=0) (n k q : R)
    (e : n*k=1+1031*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem half_nonlinear_constants (hp : (1031:R)=0) :
    (8288160407995023360000:R)≠0 ∧ (67737600:R)≠0 ∧ (-1451520:R)≠0 := by
  exact ⟨live_of_integer_identity hp _ 352 2829711409907127277129 (by norm_num),
    live_of_integer_identity hp _ 606 39814729 (by norm_num),
    live_of_integer_identity hp _ 588 (-827831) (by norm_num)⟩

theorem half_nonlinear_first_ne (a w : R) (hp : (1031:R)=0)
    (na : a≠0) (notLinear : 2*w≠1) :
    (cofactors (halfBorderCols a w)).k0≠0 := by
  rw [(half_border_cofactor_reads a w).1]
  exact mul_ne_zero (mul_ne_zero (half_nonlinear_constants hp).1 na)
    (sub_ne_zero.mpr (Ne.symm notLinear))

theorem half_nonlinear_ratio_data (a w L Rr : R) (hp : (1031:R)=0) (na : a≠0)
    (lfit : L*(cofactors (halfBorderCols a w)).k0=(cofactors (halfBorderCols a w)).k1)
    (rfit : Rr*(cofactors (halfBorderCols a w)).k0=(cofactors (halfBorderCols a w)).k2)
    (live : (cofactors (halfBorderCols a w)).k0≠0) :
    2*L+a≠0 ∧ 56*Rr=168*w-51 := by
  let q:=cofactors (halfBorderCols a w)
  obtain ⟨e0,e1,e2⟩:=half_border_cofactor_reads a w
  change q.k0=8288160407995023360000*a*(1-2*w) at e0
  change 56*q.k1=8288160407995023360000*a^2*(56*w-27) at e1
  change 56*q.k2=(168*w-51)*q.k0 at e2
  change L*q.k0=q.k1 at lfit
  change Rr*q.k0=q.k2 at rfit
  have Lread : 56*(1-2*w)*L=a*(56*w-27):=by
    apply mul_left_cancel₀ (mul_ne_zero (half_nonlinear_constants hp).1 na)
    linear_combination 56*lfit+e1-56*L*e0
  constructor
  · intro z
    apply na
    linear_combination 28*(1-2*w)*z-Lread
  · apply mul_right_cancel₀ live
    linear_combination 56*rfit+e2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
