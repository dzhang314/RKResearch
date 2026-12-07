module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCross
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartResidue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The half-linear pivot and rear clock require only these few
literal factorial moments. The normalizations retain the common
integer mass 40320. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R : Type*} [CommRing R]

def halfLinearRightResidue (r : R) : Head4 R := ⟨0,r,-3,6⟩

theorem half_linear_strict_reads (r : R) :
    strictSlot 0 (readPair (e0:Head4 R) e0)= -40320 ∧
    strictSlot 0 (readPair (e1:Head4 R) e0)= -20160 ∧
    strictSlot 0 (readPair e0 (halfLinearRightResidue r))= -(20160*r-10080) := by
  norm_num [strictSlot,readPair,Head4.eval,Head4.e0,Head4.e1,halfLinearRightResidue,massMoment]
  ring

theorem half_linear_rear_cross :
    crossDen (readPair (e0:Head4 R) e0) (readPair e1 e0)=135475200 ∧
    crossNum 0 (readPair (e0:Head4 R) e0) (readPair e1 e0)= -135475200 := by
  norm_num [crossDen,crossNum,strictSlot,readPair,Head4.eval,Head4.e0,Head4.e1,massMoment]

theorem half_linear_pivot_residues [IsDomain R] (r lam k : R)
    (hp : (1031:R)=0) (right : 5*r=3)
    (left_fit : (-20160:R)=lam*(-40320))
    (right_fit : -(20160*r-10080)=k*(-40320)) :
    2*lam=1 ∧ 20*k=1 ∧
      5*(Head4.comb 1 (halfLinearRightResidue r) (-k) e0).eval 3= -12 := by
  have m:=residue_mass_ne hp
  have hL : 2*lam=1:=by
    apply mul_right_cancel₀ m
    linear_combination 2*left_fit
  have hK : 20*k=1:=by
    apply mul_right_cancel₀ m
    linear_combination 20*right_fit+80640*right
  refine ⟨hL,hK,?_⟩
  norm_num [Head4.comb,halfLinearRightResidue,Head4.e0,Head4.eval,massMoment]
  linear_combination 336*right-420*hK

theorem half_linear_rear_scalar_ne [Nontrivial R] (hp : (1031:R)=0) :
    (135475200:R)≠0 := by
  have e : (135475200:R)*303=1+1031*39814729:=by norm_num
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem half_linear_fourth_moment_ne [Nontrivial R] (hp : (1031:R)=0)
    (r : R) (fit : 5*r= -12) : r≠0 := by
  have n : (12:R)≠0:=by
    have e : (12:R)*86=1+1031:=by norm_num
    intro z
    rw [z,zero_mul,hp,add_zero] at e
    exact zero_ne_one e
  intro z
  rw [z,mul_zero] at fit
  exact neg_ne_zero.mpr n fit.symm

theorem half_linear_front_units [Nontrivial R] (hp : (1031:R)=0)
    (a b : R) (a0 : a=360) (b0 : b=228) : 2*b-a≠0 ∧ 4*b-3*a≠0 := by
  rw [a0,b0]
  constructor
  · have e : (2*228-360:R)*784=1+1031*73:=by norm_num
    intro z
    rw [z,zero_mul,hp,zero_mul,add_zero] at e
    exact zero_ne_one e
  · have e : (4*228-3*360:R)*583=1+1031*(-95):=by norm_num
    intro z
    rw [z,zero_mul,hp,zero_mul,add_zero] at e
    exact zero_ne_one e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
