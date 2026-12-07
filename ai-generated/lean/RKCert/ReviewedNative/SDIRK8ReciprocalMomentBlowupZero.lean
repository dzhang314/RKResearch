module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentBlowupHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The zero-center blowup V/x is integral. The generic border
uses two first-order small head terms and one squared small term. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K] [CharZero K]

theorem zero_blowup_mem (T : ValuationSubring K) (x a b V : T)
    (c4 c5 edge alpha delta : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : IsLocalRing.residue T V=0) (n2 : (V:K)-2≠0) :
    (V:K)/(x:K)∈T := by
  by_contra outside
  let ρ:=IsLocalRing.residue T
  have n1bar : ρ (V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have ncbar : ρ (2*V-1)≠0:=by norm_num [ρ,center,map_ofNat]
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have nc : 2*(V:K)-1≠0:=coe_ne_zero_of_residue_ne T (2*V-1) ncbar
  have nv : (V:K)≠0:=numerator_ne_of_outside_ratio T _ _ outside
  obtain ⟨np0,np1,eA,eB,eD⟩:=rear_ratios_cancelled (V:K) nv n1 nc n2
  have rs:=small_ratio_inverse T (V:K) (x:K) outside
  have mA : (-(2*(V:K)-1)*((V:K)-2)/((V:K)-1))∈T:=
    unit_quotient_mem T (-(2*V-1)*(V-2)) (V-1) n1bar
  have As : ResidueSmall T (headP1 (V:K)/headP0 (V:K)*(x:K)):=by
    rw [eA,show -(2*(V:K)-1)*((V:K)-2)/((V:K)*((V:K)-1))*(x:K)=
      (-(2*(V:K)-1)*((V:K)-2)/((V:K)-1))*((x:K)/(V:K)) by
        field_simp [nv,n1] <;> ring]
    exact integral_mul_small T mA rs
  have mB : (((V:K)-1)*((V:K)-2))∈T:=((V-1)*(V-2):T).property
  have Bs : ResidueSmall T (2*headP2 (V:K)/headP0 (V:K)*(x:K)^2):=by
    rw [eB,show ((V:K)-1)*((V:K)-2)/(V:K)^2*(x:K)^2=
      ((V:K)-1)*((V:K)-2)*((x:K)/(V:K))^2 by field_simp [nv] <;> ring]
    exact integral_mul_small T mB (small_square T rs)
  have mD : (-2*((V:K)-1)^2/(2*(V:K)-1))∈T:=
    unit_quotient_mem T (-2*(V-1)^2) (2*V-1) ncbar
  have Ds : ResidueSmall T (4*headP2 (V:K)/headP1 (V:K)*(x:K)):=by
    rw [eD,show (-2:K)*((V:K)-1)^2/((V:K)*(2*(V:K)-1))*(x:K)=
      ((-2:K)*((V:K)-1)^2/(2*(V:K)-1))*((x:K)/(V:K)) by
        field_simp [nv,nc] <;> ring]
    exact integral_mul_small T mD rs
  exact generic_impossible_of_small_terms T x a b c4 c5 edge alpha delta (V:K) p
    nx np0 np1 As Bs Ds small na hp

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
