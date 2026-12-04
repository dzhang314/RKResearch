module

public import RKCert.ReviewedNative.SDIRK8FifthTapSolvedRow
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Scalar formulas for the two fifth-site moments, the fourth-site head,
and its fifth-site strict derivative. They involve only clocks, the regular
pencil coefficients, and two entries of the normalized fourth row. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
open CausalFour DepthNine.Frame FourthTaps
variable {I K : Type*} [Field K] [CharZero K]

def cramerPair (g t y diff r w : K) : K×K :=
  let v:=t/g
  let E:=forcing g v y
  let J:=w*diff*slope v*(y-t)*y
  let det:=cU g v y*hV v r-cV v*hU v t y diff r w
  ((E*hV v r-cV v*J)/det,(cU g v y*J-hU v t y diff r w*E)/det)

def headValue (g t h U : K) := g^3*(slope (t/g)*(h-t)*h-feed (t/g)*U)
def headNext (g t y U V : K) := g^3*(slope (t/g)*(V-t*U)-feed (t/g)*(2*V-y*U))

theorem scaled_head {M : (I→K)→ₗ[K](I→K)} {h z : I→K} {g t : K} (i : I)
    (ng : g≠0) (seed : M z=h*z) (nz : z i≠0) :
    rawHead M h z g t i/z i=headValue g t (h i) (M (M z) i/z i):=by
  let v:=t/g
  have vt : v*g=t:=div_mul_cancel₀ _ ng
  have f : rawFeed g t=g^3*feed v:=by rw [←vt];unfold rawFeed rawBeta feed beta;ring
  have ss : rawSlope g t=g^3*slope v:=by rw [←vt];unfold rawSlope slope;ring
  change (rawSlope g t*((h i-t*1)*M z i)-rawFeed g t*M (M z) i)/z i=_
  rw [f,ss,show M z i=h i*z i from congrFun seed i]
  change _=g^3*(slope v*(h i-t)*h i-feed v*(M (M z) i/z i))
  field_simp [nz]

theorem normalized_cramers {M : (I→K)→ₗ[K](I→K)} {h z : I→K} {g t a r w : K}
    (i : I) (ng : g≠0) (nz : z i≠0) (laws : OpeningLaws M h z g t)
    (spectral : w*(h i+g-a)*rawHead M h z g t i=r*M (rawHead M h z g t) i)
    (gate : r*clockGate g (t/g) (h i+g)+6*beta (t/g)*feed (t/g)*w*(h i+g-a)≠0) :
    let S:=cramerPair g t (h i) (h i+g-a) r w
    M (M z) i/z i=S.1 ∧ M (h*(h*z)) i/z i=S.2 ∧
      M (rawHead M h z g t) i/z i=headNext g t (h i) S.1 S.2:=by
  obtain ⟨det,cube,u,v,step⟩:=operator_moments i ng laws spectral gate
  let S:=cramerPair g t (h i) (h i+g-a) r w
  have a₁ : M (M z) i/z i=S.1:=by
    apply (div_eq_div_iff nz det).2
    linear_combination u
  have a₂ : M (h*(h*z)) i/z i=S.2:=by
    apply (div_eq_div_iff nz det).2
    linear_combination v
  refine ⟨a₁,a₂,?_⟩
  change _=headNext g t (h i) S.1 S.2
  rw [←a₁,←a₂,step,cube]
  unfold headNext
  ring

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
