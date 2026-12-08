module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalResidue
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The B-factor ordinary base and doubled alternate have a unit
first mass. The pivot's fourth right moment is exactly -4/5.
These seven literal moment reads pay the rear and front clocks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

section Ring
variable {R : Type*} [CommRing R]

theorem zero_B_base_reads (t w : R) (fit : 2*t=w^2) (root : 5*(w*(w+1))+1=0) :
    (⟨t,w,1,0⟩:Head4 R).eval 0=2688 ∧
    (⟨t,w,1,0⟩:Head4 R).eval 1=336*(4-5*(2*w+1)) ∧
    (⟨t,w,1,0⟩:Head4 R).eval 2=504-840*(2*w+1) ∧
    (⟨t,w,1,0⟩:Head4 R).eval 3=140-252*(2*w+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [Head4.eval,massMoment]
    linear_combination 20160*fit+4032*root
  · norm_num [Head4.eval,massMoment]
    linear_combination 10080*fit+2016*root
  · norm_num [Head4.eval,massMoment]
    linear_combination 3360*fit+672*root
  · norm_num [Head4.eval,massMoment]
    linear_combination 840*fit+168*root

theorem zero_B_alt_reads (w r : R) (rfit : 60*r=3*(2*w+1)-2) :
    (⟨-r,0,w,2⟩:Head4 R).eval 0=1344*(2*w+2) ∧
    (⟨-r,0,w,2⟩:Head4 R).eval 3=44-56*(2*w+1) := by
  constructor
  · norm_num [Head4.eval,massMoment]
    linear_combination -672*rfit
  · norm_num [Head4.eval,massMoment]
    linear_combination -28*rfit

theorem zero_B_rear_cross (t w : R) (fit : 2*t=w^2) (root : 5*(w*(w+1))+1=0) :
    let h : Head4 R:=⟨t,w,1,0⟩
    crossDen (readPair e0 h) (readPair e1 h)=112896*(9-20*(2*w+1)) ∧
    crossNum 0 (readPair e0 h) (readPair e1 h)=(-27-60*(2*w+1))*crossDen (readPair e0 h) (readPair e1 h) := by
  obtain ⟨h0,h1,h2,_⟩:=zero_B_base_reads t w fit root
  have u2 : 5*(2*w+1)^2=1:=by linear_combination 4*root
  have den : crossDen (readPair e0 (⟨t,w,1,0⟩:Head4 R))
      (readPair e1 (⟨t,w,1,0⟩:Head4 R))=112896*(9-20*(2*w+1)):=by
    norm_num [crossDen,readPair,Head4.e0,Head4.e1]
    rw [h0,h1,h2]
    linear_combination 564480*u2
  have num : crossNum 0 (readPair e0 (⟨t,w,1,0⟩:Head4 R))
      (readPair e1 (⟨t,w,1,0⟩:Head4 R))= -3*112896:=by
    norm_num [crossNum,strictSlot,readPair,Head4.e0,Head4.e1]
    rw [h0,h1,h2]
    linear_combination 564480*u2
  refine ⟨den,?_⟩
  rw [den,num]
  linear_combination -27095040*u2

end Ring

variable {R : Type*} [Field R]

theorem zero_B_rear_scalar_ne (w : R) (hp : (1031:R)=0) (root : 5*(w*(w+1))+1=0) :
    112896*(9-20*(2*w+1))≠0 := by
  have u2:=zero_B_u_squared w root
  have e : (9-20*(2*w+1))*(9+20*(2*w+1))=1:=by linear_combination -80*u2
  apply mul_ne_zero (zero_exception_constant_ne hp _ 688 75337 (by norm_num))
  intro gone
  rw [gone,zero_mul] at e
  exact zero_ne_one e

theorem zero_B_pivot_residue (t w r lam k : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (root : 5*(w*(w+1))+1=0) (rfit : 60*r=3*(2*w+1)-2)
    (lfit : lam*(⟨t,w,1,0⟩:Head4 R).eval 0=(⟨t,w,1,0⟩:Head4 R).eval 1)
    (kfit : k*(⟨t,w,1,0⟩:Head4 R).eval 0=(⟨-r,0,w,2⟩:Head4 R).eval 0) :
    lam≠0 ∧ 5*(Head4.comb 1 (⟨-r,0,w,2⟩:Head4 R) (-k) ⟨t,w,1,0⟩).eval 3= -4 := by
  obtain ⟨h0,h1,_,h3⟩:=zero_B_base_reads t w fit root
  obtain ⟨g0,g3⟩:=zero_B_alt_reads w r rfit
  have u2:=zero_B_u_squared w root
  rw [h0,h1] at lfit
  rw [h0,g0] at kfit
  have n1344 : (1344:R)≠0:=zero_exception_constant_ne hp _ 56 73 (by norm_num)
  have kk : 2*k=2*w+2:=by
    apply mul_left_cancel₀ n1344
    linear_combination kfit
  refine ⟨?_,?_⟩
  · have e : (4-5*(2*w+1))*(4+5*(2*w+1))=11:=by linear_combination -5*u2
    have u : 4-5*(2*w+1)≠0:=by
      intro gone
      rw [gone,zero_mul] at e
      exact zero_exception_constant_ne hp _ 375 4 (by norm_num) e.symm
    intro gone
    rw [gone,zero_mul] at lfit
    exact mul_ne_zero (zero_exception_constant_ne hp _ 224 73 (by norm_num)) u lfit.symm
  · have comb : (Head4.comb 1 (⟨-r,0,w,2⟩:Head4 R) (-k) ⟨t,w,1,0⟩).eval 3=
        (⟨-r,0,w,2⟩:Head4 R).eval 3-k*(⟨t,w,1,0⟩:Head4 R).eval 3:=by
      unfold Head4.comb Head4.eval
      ring
    rw [comb,g3,h3]
    apply mul_left_cancel₀ (residue_two_ne hp)
    linear_combination (-700+1260*(2*w+1))*kk+252*u2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
