module

public import RKCert.ReviewedNative.SDIRK8FourthTapCofactors
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Two scalar moments, rather than the four unknown fifth-row taps, detect
a lost signed weight. No division or squaring of a signed row is used. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
open FourthTaps
variable {K : Type*} [Field K]

def cU (g v y : K) := 2*((1+beta v)*y-beta v*g)
def cV (v : K) := -3*beta v
def hU (v t y diff r w : K) := r*(feed v*y-slope v*t)+w*feed v*diff
def hV (v r : K) := r*(slope v-2*feed v)

theorem determinant_factor (g v t y diff r w : K) (vt : v*g=t) :
    2*(cU g v y*hV v r-cV v*hU v t y diff r w) =
      r*clockGate g v (y+g)+6*beta v*feed v*w*diff:=by
  rw [←vt]
  unfold cU cV hU hV clockGate
  ring

/-- A nonzero projective derivative tap cannot disappear in a zero-weight
row once the two scalar moment equations are independent. -/
theorem no_lost_weight {U V Y m head z E J g v t y diff r w : K}
    (det : cU g v y*hV v r-cV v*hU v t y diff r w≠0)
    (adj : m≠0) (head3 : head≠0)
    (cub : Y=2*V-y*U)
    (lin : cU g v y*U+cV v*V=E*z)
    (sp : hU v t y diff r w*U+hV v r*V=J*z)
    (only : head*m=2*slope v*(V-t*U)-2*feed v*Y) : z≠0:=by
  intro lost
  rw [lost,mul_zero] at lin sp
  have zeroU : (cU g v y*hV v r-cV v*hU v t y diff r w)*U=0:=by
    linear_combination hV v r*lin-cV v*sp
  have zeroV : (cU g v y*hV v r-cV v*hU v t y diff r w)*V=0:=by
    linear_combination cU g v y*sp-hU v t y diff r w*lin
  have u:=(mul_eq_zero.mp zeroU).resolve_left det
  have vv:=(mul_eq_zero.mp zeroV).resolve_left det
  rw [u,vv,mul_zero,mul_zero,sub_zero] at cub
  rw [u,vv,cub,mul_zero,sub_zero,mul_zero,mul_zero,sub_zero] at only
  exact mul_ne_zero head3 adj only

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
