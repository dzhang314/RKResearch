module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfJetTransport
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfCandidateMap
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfDerivative
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLift
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentJetCongruence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual existing half-linear root has the first two
principal-power jets W=1/2−3x/4 modulo x². The entire candidate
cofactor vector transports through the same quotient; no guessed
valuation orders or Hensel existence are used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower Polynomial Head4

variable {K : Type*} [Field K]

theorem half_residue_twenty_ne {R : Type*} [CommRing R] [Nontrivial R]
    (hp : (1031:R)=0) : (20:R)≠0 := by
  have e : (20:R)*464=1+1031*9:=by norm_num
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem half_linear_root_jet (T : ValuationSubring K)
    (x a b V W c d : T) (h : Head4 T)
    (equations : HalfScalarEquations x V W c d h)
    (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : 2*IsLocalRing.residue T V=1) (linear : 2*IsLocalRing.residue T W=1)
    (root : (halfPoly x a b c d h).eval W=0) :
    ∃ H : T, 2*H=1 ∧ Near x 1 W H ∧ Near x 2 W (H-3*H^2*x) ∧
      (cofactors (chartCols x a b h ⟨0,0,c*W,d⟩ h.shift)).map (jetMap x 2)=
        cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b)) := by
  let ρ:=IsLocalRing.residue T
  have xs : ρ x=0:=small
  have n2 : ρ (2:T)≠0:=by simpa [ρ,map_ofNat] using residue_two_ne hp
  let H:=unitReciprocal T (2:T) n2
  have hH : 2*H=1:=by
    apply Subtype.ext
    exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T (2:T) n2)
  have u2:=residue_ne_isUnit T (2:T) n2
  have n20 : ρ (20:T)≠0:=by simpa [ρ,map_ofNat] using half_residue_twenty_ne hp
  have u20:=residue_ne_isUnit T (20:T) n20
  obtain ⟨nv,n1⟩:=half_base_units T V center
  have uc:=residue_ne_isUnit T (V*(V-1)) (by rw [map_mul];exact mul_ne_zero nv n1)
  have ud:=residue_ne_isUnit T (V^2) (by rw [map_pow];exact pow_ne_zero 2 nv)
  have Hρ : 2*ρ H=1:=by
    simpa only [map_mul,map_ofNat,map_one] using congrArg ρ hH
  have same : ρ W=ρ H:=mul_left_cancel₀ (residue_two_ne hp) (linear.trans Hρ.symm)
  obtain ⟨hρ,cρ,dρ,_⟩:=half_scalar_jet_transport ρ x V W c d H h equations
    hH u2 uc ud (by simp [xs]) (by rw [xs,zero_mul])
  have c0 : ρ c= -6:=by simpa only [xs,add_zero] using cρ
  have d0 : ρ d=6:=by simp only [xs,mul_zero,sub_zero] at dρ;exact dρ
  have deriv:=half_poly_derivative_live ρ x a b c d h small hρ c0 d0 na hp (ρ H) Hρ
  let P:=halfPoly x a b c d h
  let f1:=jetMap x 1
  have x1 : f1 x=0:=by simpa only [pow_one] using jet_power_zero x 1
  have nil1 : (f1 x)^2=0:=by simp [x1]
  obtain ⟨hh1,_cc1,dd1,alt1⟩:=half_scalar_jet_transport f1 x V W c d H h equations
    hH u2 uc ud nil1 (by rw [x1,zero_mul])
  have H1 : f1 (H-3*H^2*x)=f1 H:=by
    rw [map_sub,map_mul,x1,mul_zero,sub_zero]
  rw [H1] at alt1
  have u201 : IsUnit (20:JetRing x 1):=by simpa only [map_ofNat] using u20.map f1
  have van1:=half_poly_candidate_vanish f1 x a b c d H h hh1 alt1 dd1 nil1 u201
  have nearP1 : Near x 1 (P.eval H) 0:=by
    apply (near_iff_jet x 1 _ _).2
    change f1 (P.eval H)=f1 0
    rw [map_zero]
    exact van1
  have approx1 : x^1∣P.eval H:=by simpa only [Near,sub_zero] using nearP1
  have first:=polynomial_near_of_simple_residue_root T P W H x 1 same deriv root approx1
  let f2:=jetMap x 2
  have nil2 : (f2 x)^2=0:=jet_power_zero x 2
  have wrel : f2 x*(f2 W-f2 H)=0:=by
    obtain ⟨q,e⟩:=first
    have hE:=congrArg f2 e
    simp only [map_sub,map_mul,map_pow,pow_one] at hE
    rw [hE,←mul_assoc,←pow_two,nil2,zero_mul]
  obtain ⟨hh2,_cc2,dd2,alt2⟩:=half_scalar_jet_transport f2 x V W c d H h equations
    hH u2 uc ud nil2 wrel
  let Wstar:=H-3*H^2*x
  have starρ : ρ Wstar=ρ H:=by simp [Wstar,xs]
  have same2 : ρ W=ρ Wstar:=same.trans starρ.symm
  have deriv2 : (P.map ρ).derivative.eval (ρ Wstar)≠0:=by rw [starρ];exact deriv
  have u202 : IsUnit (20:JetRing x 2):=by simpa only [map_ofNat] using u20.map f2
  have van2:=half_poly_candidate_vanish f2 x a b c d Wstar h hh2 alt2 dd2 nil2 u202
  have nearP2 : Near x 2 (P.eval Wstar) 0:=by
    apply (near_iff_jet x 2 _ _).2
    change f2 (P.eval Wstar)=f2 0
    rw [map_zero]
    exact van2
  have approx2 : x^2∣P.eval Wstar:=by simpa only [Near,sub_zero] using nearP2
  have second:=polynomial_near_of_simple_residue_root T P W Wstar x 2 same2 deriv2 root approx2
  have wactual : f2 W=f2 Wstar:=(near_iff_jet x 2 _ _).1 second
  have ractual : f2 c*f2 W= -3+5*f2 x:=by rw [wactual];exact alt2
  exact ⟨H,hH,first,second,half_candidate_cofs_map f2 x a b c d W h hh2 ractual dd2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
