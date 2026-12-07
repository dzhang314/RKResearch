module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPrincipalPower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The shared cancellation in the two linear rank-one middle charts.
All remainder terms are explicit multiples of x³. The only cancelled
unit is the paid first strict row ratio. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {R : Type*} [CommRing R]

theorem rank_one_middle_read
    (x lam a b d r0 r1 r2 r3 r4 eI eE eC f0 f1 f2 : R)
    (unit : IsUnit lam)
    (hI : r1-lam*r0+x^2*(d*r2-b*r3)+x^3*eI=0)
    (hE : r2-lam*r1+x^2*(d*r3-b*r4)+x^3*eE=0)
    (hC : 2*r2-lam*r1+x^2*(3*d*r3-4*b*r4)+x^3*eC=0)
    (base : r0+(b-a)*x^2*r2+x^3*f0=
      x*(r1+(b-a)*x^2*r3+x^3*f1)) :
    ∃ e c : R,
      r1+(b-a)*x^2*r3+x^3*f1=x^2*((2*b-a)*r3+x*e) ∧
      r1+3*(b-a)*x^2*r3+x^3*f2=x^2*((4*b-3*a)*r3+x*c) := by
  have d1 : x^2∣lam*r1 := by
    refine ⟨-d*r3+2*b*r4-x*(eC-2*eE),?_⟩
    linear_combination hC-2*hE
  obtain ⟨q1,read1⟩:=dvd_mul_unit_cancel unit d1
  let q2:=lam*q1-d*r3+b*r4-x*eE
  have read2 : r2=x^2*q2 := by
    unfold q2
    linear_combination hE+lam*read1
  let q0:=q1+(b-a)*r3+x*f1-(b-a)*x*q2-f0
  have read0 : r0=x^3*q0 := by
    unfold q0
    linear_combination base+x*read1-(b-a)*x^2*read2
  let lead:=lam*q0-x*d*q2-eI
  have leading : r1=b*x^2*r3+x^3*lead := by
    unfold lead
    linear_combination hI+lam*read0-x^2*d*read2
  refine ⟨lead+f1,lead+f2,?_,?_⟩
  · linear_combination leading
  · linear_combination leading

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
