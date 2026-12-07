module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLift
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfPoly
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfScalarEquations
import Mathlib.Tactic.Ring

@[expose] public section

/-! Extract the common scalar equations from the actual lifted half
chart. Coefficients are units' quotients in the valuation ring; the
actual head and its field kernel are unchanged. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K] [CharZero K]

theorem actual_half_scalar_equations (T : ValuationSubring K)
    (x a b V W : T) (beta : K) (D : LiftedChart T x a b beta)
    (nx : (x:K)≠0) (center : 2*IsLocalRing.residue T V=1)
    (wval : (W:K)=(2*(V:K)-1)/(x:K))
    (hm : D.h.map T.subtype=simpleHead (x:K) (V:K))
    (rm : D.rh.map T.subtype=halfRhat (V:K) (W:K)) (rz : D.rz=D.h.shift) :
    ∃ c d : T, HalfScalarEquations x V W c d D.h ∧
      D.rh=⟨0,0,c*W,d⟩ ∧ (halfPoly x a b c d D.h).eval W=0 := by
  obtain ⟨nvbar,n1bar⟩:=half_base_units T V center
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have dc : IsLocalRing.residue T (V*(V-1))≠0:=by
    rw [map_mul]
    exact mul_ne_zero nvbar n1bar
  have dd : IsLocalRing.residue T (V^2)≠0:=by
    rw [map_pow]
    exact pow_ne_zero 2 nvbar
  let c:=unitQuotient T (2-V) (V*(V-1)) dc
  let d:=unitQuotient T (2*(V-1)*(V-2)) (V^2) dd
  have cval : (c:K)=(2-(V:K))/((V:K)*((V:K)-1)):=coe_unitQuotient T _ _ dc
  have dval : (d:K)=2*((V:K)-1)*((V:K)-2)/(V:K)^2:=coe_unitQuotient T _ _ dd
  have ceq : c*(V*(V-1))=2-V:=by
    apply Subtype.ext
    change (c:K)*((V:K)*((V:K)-1))=2-(V:K)
    rw [cval,div_mul_cancel₀ _ (mul_ne_zero nv n1)]
  have deq : d*V^2=2*(V-1)*(V-2):=by
    apply Subtype.ext
    change (d:K)*(V:K)^2=2*((V:K)-1)*((V:K)-2)
    rw [dval,div_mul_cancel₀ _ (pow_ne_zero 2 nv)]
  have coordK : 2*(V:K)-1=(x:K)*(W:K):=by
    rw [wval,mul_comm (x:K),div_mul_cancel₀ _ nx]
  have coord : 2*V-1=x*W:=Subtype.ext coordK
  have rh : D.rh=⟨0,0,c*W,d⟩:=by
    apply Head4.eq_fields
    · exact Subtype.ext (congrArg Head4.h0 rm)
    · exact Subtype.ext (congrArg Head4.h1 rm)
    · apply Subtype.ext
      have e:=congrArg Head4.h2 rm
      change (D.rh.h2:K)=(2-(V:K))*(W:K)/((V:K)*((V:K)-1)) at e
      change (D.rh.h2:K)=(c:K)*(W:K)
      rw [e,cval]
      ring
    · apply Subtype.ext
      exact (congrArg Head4.h3 rm).trans dval.symm
  have rem:=half_remainder (x:K) (V:K) (W:K) nv n1 coordK
  rw [←hm,←rm] at rem
  have h0 : D.h.h0=1:=Subtype.ext (congrArg Head4.h0 hm)
  have h3 : D.h.h3=0:=Subtype.ext (congrArg Head4.h3 hm)
  have h1 : D.h.h1=x^2*(c*W):=by
    have e:=congrArg Head4.h2 rem
    change (D.h.h1:K)=(x:K)^2*(D.rh.h2:K) at e
    rw [rh] at e
    exact Subtype.ext e
  have h2 : 2*D.h.h2=x^2*d:=by
    have e:=congrArg Head4.h3 rem
    change 2*(D.h.h2:K)=(x:K)^2*(D.rh.h3:K) at e
    rw [rh] at e
    exact Subtype.ext e
  refine ⟨c,d,⟨coord,ceq,deq,h0,h1,h2,h3⟩,rh,?_⟩
  rw [halfPoly_eval,←rh,←rz]
  exact D.segre_zero nx

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
