module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The clean front normalization is integral at the prescribed
orientation and its two residue coefficients are exactly 360,228.
This is a scalar bridge only; no tableau or reciprocal clock root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

theorem clean_front_integral_lift (T : ValuationSubring K) (u : T)
    (orientation : IsLocalRing.residue T u=559)
    (hp : (1031:IsLocalRing.ResidueField T)=0) :
    ∃ a b : T,
      (a:K)=(2+6*(u:K))⁻¹*(2-4*(u:K)) ∧
      (b:K)=(2+6*(u:K))⁻¹*(4*(u:K)-8) ∧
      IsLocalRing.residue T a=360 ∧ IsLocalRing.residue T b=228 ∧
      IsLocalRing.residue T a≠0 ∧ IsLocalRing.residue T b≠0 ∧
      2+6*(u:K)≠0 := by
  let ρ:=IsLocalRing.residue T
  let d : T:=2+6*u
  let n : T:=2-4*u
  let m : T:=4*u-8
  have guards:=residue_front_units hp
  have nd : ρ d≠0:=by simpa [ρ,d,orientation,map_ofNat] using guards.1
  have nn : ρ n≠0:=by simpa [ρ,n,orientation,map_ofNat] using guards.2.1
  have nm : ρ m≠0:=by simpa [ρ,m,orientation,map_ofNat] using guards.2.2
  let a:=unitQuotient T n d nd
  let b:=unitQuotient T m d nd
  have ea : (a:K)=(2+6*(u:K))⁻¹*(2-4*(u:K)):=by
    calc
      _=(n:K)/(d:K):=coe_unitQuotient T n d nd
      _=_:=by
        change (2-4*(u:K))/(2+6*(u:K))=(2+6*(u:K))⁻¹*(2-4*(u:K))
        rw [div_eq_mul_inv]
        exact mul_comm _ _
  have eb : (b:K)=(2+6*(u:K))⁻¹*(4*(u:K)-8):=by
    calc
      _=(m:K)/(d:K):=coe_unitQuotient T m d nd
      _=_:=by
        change (4*(u:K)-8)/(2+6*(u:K))=(2+6*(u:K))⁻¹*(4*(u:K)-8)
        rw [div_eq_mul_inv]
        exact mul_comm _ _
  have ra : ρ a=ρ n/ρ d:=residue_unitQuotient T n d nd
  have rb : ρ b=ρ m/ρ d:=residue_unitQuotient T m d nd
  have a360 : ρ a=360:=by
    rw [ra]
    apply (div_eq_iff nd).2
    have e : (360:IsLocalRing.ResidueField T)*(2+6*559)=2-4*559+1031*1174:=by norm_num
    rw [hp,zero_mul,add_zero] at e
    simpa [ρ,n,d,orientation,map_ofNat] using e.symm
  have b228 : ρ b=228:=by
    rw [rb]
    apply (div_eq_iff nd).2
    have e : (228:IsLocalRing.ResidueField T)*(2+6*559)=4*559-8+1031*740:=by norm_num
    rw [hp,zero_mul,add_zero] at e
    simpa [ρ,m,d,orientation,map_ofNat] using e.symm
  exact ⟨a,b,ea,eb,a360,b228,by rw [ra];exact div_ne_zero nn nd,
    by rw [rb];exact div_ne_zero nm nd,coe_ne_zero_of_residue_ne T d nd⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
