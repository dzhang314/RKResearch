module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalResidue
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The A base has zero mass and a unit next moment. A swapped left
leg gives the front clock with a live cross denominator, while the
ordinary rear cross has exactly the square of that next moment. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

theorem zero_A_base_reads (t w : R) (fit : 2*t=w^2) (root : 3*(w*(w+1))+1=0) :
    (⟨t,w,1,0⟩:Head4 R).eval 0=0 ∧
    (⟨t,w,1,0⟩:Head4 R).eval 1= -1680*(2*w+1) ∧
    (⟨t,w,1,0⟩:Head4 R).eval 2=56-840*(2*w+1) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Head4.eval,massMoment]
    linear_combination 20160*fit+6720*root
  · norm_num [Head4.eval,massMoment]
    linear_combination 10080*fit+3360*root
  · norm_num [Head4.eval,massMoment]
    linear_combination 3360*fit+1120*root

theorem zero_A_alt_reads (w r : R) (rfit : 12*r=2*w+1) :
    (⟨-r,0,w,2⟩:Head4 R).eval 1= -840*(2*w+1)-168 ∧
    (⟨-r,0,w,2⟩:Head4 R).eval 2= -392*(2*w+1)-56 := by
  constructor
  · norm_num [Head4.eval,massMoment]
    linear_combination -1680*rfit
  · norm_num [Head4.eval,massMoment]
    linear_combination -560*rfit

theorem zero_mass_rear_cross (h : Head4 R) (gone : h.eval 0=0) :
    crossDen (readPair (e0:Head4 R) h) (readPair e1 h)=(h.eval 1)^2 ∧
    crossNum 0 (readPair (e0:Head4 R) h) (readPair e1 h)=(h.eval 1)^2 := by
  constructor
  · norm_num [crossDen,readPair,Head4.e0,Head4.e1,gone]
    ring
  · norm_num [crossNum,strictSlot,readPair,Head4.e0,Head4.e1,gone]
    ring

theorem zero_A_front_cross (t w r : R) (fit : 2*t=w^2)
    (root : 3*(w*(w+1))+1=0) (rfit : 12*r=2*w+1) :
    let h : Head4 R:=⟨t,w,1,0⟩
    let g : Head4 R:=⟨-r,0,w,2⟩
    3*crossDen (readPair e1 h) (readPair e1 g)= -75264 ∧
    crossNum 0 (readPair e1 h) (readPair e1 g)=2*crossDen (readPair e1 h) (readPair e1 g) := by
  obtain ⟨_,h1,h2⟩:=zero_A_base_reads t w fit root
  obtain ⟨g1,g2⟩:=zero_A_alt_reads w r rfit
  constructor
  · norm_num [crossDen,readPair,Head4.e1]
    rw [h1,h2,g1,g2]
    linear_combination 188160*root
  · norm_num [crossNum,crossDen,strictSlot,readPair,Head4.e1]
    ring

variable [IsDomain R]

theorem zero_A_next_mass_ne (t w : R) (hp : (1031:R)=0)
    (fit : 2*t=w^2) (root : 3*(w*(w+1))+1=0) :
    (⟨t,w,1,0⟩:Head4 R).eval 1≠0 := by
  rw [(zero_A_base_reads t w fit root).2.1]
  exact mul_ne_zero (neg_ne_zero.mpr (zero_exception_constant_ne hp _ 251 409 (by norm_num)))
    (mul_ne_zero_iff.mp (zero_A_factor_guards w hp root).1).2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
