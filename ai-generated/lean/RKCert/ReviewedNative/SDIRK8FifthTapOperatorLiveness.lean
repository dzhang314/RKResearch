module

public import RKCert.ReviewedNative.SDIRK8FifthTapMoments
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Literal operator proof of signed-weight liveness. Its two unknown moments are
actual evaluations of M²z and M(h²z), not values in a putative normalized tableau. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
open CausalFour DepthNine.Frame FourthTaps
variable {K I : Type*} [Field K] [CharZero K]

theorem operator_live {M : (I→K)→ₗ[K](I→K)} {h z : I→K} {g t a r w : K} (i : I) (ng : g≠0)
    (laws : OpeningLaws M h z g t)
    (spectral : w*(h i+g-a)*rawHead M h z g t i=r*M (rawHead M h z g t) i)
    (step : M (rawHead M h z g t) i≠0)
    (gate : r*clockGate g (t/g) (h i+g)+6*beta (t/g)*feed (t/g)*w*(h i+g-a)≠0) : z i≠0:=by
  let v:=t/g
  let y:=h i
  let U:=M (M z) i
  let V:=M (h*(h*z)) i
  let Y:=M (M (M z)) i
  let diff:=h i+g-a
  have vt : v*g=t:=div_mul_cancel₀ _ ng
  have f : rawFeed g t=g^3*feed v:=by rw [←vt]; unfold rawFeed rawBeta feed beta;ring
  have ss : rawSlope g t=g^3*slope v:=by rw [←vt];unfold rawSlope slope;ring
  have gb : rawBeta g t=g^2*beta v:=by rw [←vt];unfold rawBeta beta;ring
  have cub : Y=2*V-y*U:=by
    have e:=congrFun laws.cube i
    change 2*V=Y+y*U at e
    linear_combination -e
  have mh : M (h*z)=M (M z):=by rw [←laws.seed]
  have eqh : (h-t • (1:I→K))*M z=h*(h*z)-t • (M z):=by
    funext j
    change (h j-t*1)*M z j=h j*(h j*z j)-t*M z j
    rw [laws.seed,Pi.mul_apply]
    ring
  have hm : M (rawHead M h z g t) i=g^3*(slope v*(V-t*U)-feed v*Y):=by
    simp only [rawHead,map_sub,map_smul,eqh]
    change rawSlope g t*(V-t*U)-rawFeed g t*Y=_
    rw [f,ss]
    ring
  have h0 : rawHead M h z g t i=g^3*(slope v*(y-t)*y*z i-feed v*U):=by
    change rawSlope g t*((y-t*1)*M z i)-rawFeed g t*U=_
    rw [f,ss,laws.seed,Pi.mul_apply]
    dsimp only [y]
    ring
  have e:=congrFun laws.line i
  change g^2*(y*(g^2*z i+2*g*(y*z i)+2*U-y*(y*z i)))=
    rawBeta g t*M (g^2 • z+(2*g) • (h*z)+(2:K) • M (M z)-h*(h*z)) i at e
  rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul] at e
  change g^2*(y*(g^2*z i+2*g*(y*z i)+2*U-y*(y*z i)))=
    rawBeta g t*(g^2*M z i+2*g*M (h*z) i+2*Y-V) at e
  rw [gb,mh] at e
  have seed : M z i=y*z i:=congrFun laws.seed i
  rw [seed] at e
  change g^2*(y*(g^2*z i+2*g*(y*z i)+2*U-y*(y*z i)))=
    g^2*beta v*(g^2*(y*z i)+2*g*U+2*Y-V) at e
  rw [cub] at e
  have lin : cU g v y*U+cV v*V=forcing g v y*z i:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 ng)
    unfold cU cV forcing
    linear_combination e
  rw [hm,h0] at spectral
  change w*diff*(g^3*(slope v*(y-t)*y*z i-feed v*U))=r*(g^3*(slope v*(V-t*U)-feed v*Y)) at spectral
  rw [cub] at spectral
  have force : hU v t y diff r w*U+hV v r*V=w*diff*slope v*(y-t)*y*z i:=by
    apply mul_left_cancel₀ (pow_ne_zero 3 ng)
    unfold hU hV
    linear_combination -spectral
  have det : cU g v y*hV v r-cV v*hU v t y diff r w≠0:=by
    have e:=determinant_factor g v t y diff r w vt
    intro lost
    rw [lost,mul_zero] at e
    exact gate e.symm
  have hit : slope v*(V-t*U)-feed v*Y≠0:=by
    intro lost
    exact step (hm.trans (by rw [lost,mul_zero]))
  exact no_lost_weight det hit (show (2:K)≠0 by norm_num) cub lin force (by ring)

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
