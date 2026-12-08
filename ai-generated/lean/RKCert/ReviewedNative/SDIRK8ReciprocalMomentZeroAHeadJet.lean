module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroAJet
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! On the A quadratic the ordinary signed head has a genuine x
factor. Its divided mass is twice its next mass, not an inferred
quotient from a residue-field zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

theorem zero_A_head_jet (x ct cq w d : R) (nil : x^2=0)
    (root : 3*(w*(w+1))+1=0) (dFit : 3*d= -2)
    (ctFit : 4*ct=2+3*x*(w+x*d)) (cqFit : cq=1) (u4 : IsUnit (4:R)) :
    let h:=zeroHead (ct*(w+x*d)^2) (cq*(w+x*d))
    h.eval 0=x*2*h.eval 1 := by
  let W:=w+x*d
  let h:=zeroHead (ct*W^2) (cq*W)
  have c : 4*ct=2+3*x*W:=ctFit
  have e0 : 4*h.eval 0=26880*(3*(W*(W+1))+1)+120960*x*W^3:=by
    norm_num [h,zeroHead,Head4.eval,massMoment,cqFit]
    linear_combination (40320:R)*W^2*c
  have e1 : 4*h.eval 1=40320*W^2+60480*x*W^3+26880*W+6720:=by
    norm_num [h,zeroHead,Head4.eval,massMoment,cqFit]
    linear_combination (20160:R)*W^2*c
  have e : 4*h.eval 0-2*x*(4*h.eval 1)=0:=by
    rw [e0,e1]
    unfold W
    have hp (i : ℕ) (hi : 2≤i) : x^i=0:=by
      rw [show i=2+(i-2) by omega,pow_add,nil,zero_mul]
    ring_nf
    simp (disch := omega) [hp]
    linear_combination (26880+x*(40320*w-67200))*root+26880*x*(2*w+1)*dFit
  apply u4.mul_right_inj.mp
  linear_combination e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
