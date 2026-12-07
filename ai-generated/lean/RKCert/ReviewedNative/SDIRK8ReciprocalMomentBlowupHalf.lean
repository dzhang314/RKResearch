module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentCancelledRatios
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Integrality of the half-center blowup. If (2V−1)/x were outside
the valuation ring, each scaled rear term would reduce to zero and
the already checked generic border would contradict realization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

theorem numerator_ne_of_outside_ratio (T : ValuationSubring K) (y x : K)
    (outside : y/x∉T) : y≠0 := by
  intro z
  apply outside
  rw [z,zero_div]
  exact T.zero_mem

variable [CharZero K]

theorem half_blowup_mem (T : ValuationSubring K) (x a b V : T)
    (c4 c5 edge alpha delta : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (center : 2*IsLocalRing.residue T V=1) (n2 : (V:K)-2≠0) :
    (2*(V:K)-1)/(x:K)∈T := by
  by_contra outside
  let ρ:=IsLocalRing.residue T
  have nvbar : ρ V≠0:=by
    intro z
    have h:=center
    rw [show IsLocalRing.residue T V=0 from z,mul_zero] at h
    exact zero_ne_one h
  have n1bar : ρ (V-1)≠0:=by
    intro z
    have e : ρ V=1:=sub_eq_zero.mp (by simpa [ρ] using z)
    have h:=center
    rw [show IsLocalRing.residue T V=1 from e,mul_one] at h
    have bad : (1:IsLocalRing.ResidueField T)=0:=by linear_combination h
    exact one_ne_zero bad
  have nv : (V:K)≠0:=coe_ne_zero_of_residue_ne T V nvbar
  have n1 : (V:K)-1≠0:=coe_ne_zero_of_residue_ne T (V-1) n1bar
  have nc : 2*(V:K)-1≠0:=numerator_ne_of_outside_ratio T _ _ outside
  obtain ⟨np0,np1,eA,eB,eD⟩:=rear_ratios_cancelled (V:K) nv n1 nc n2
  have xs : ResidueSmall T (x:K):=⟨x,rfl,small⟩
  have rs:=small_ratio_inverse T (2*(V:K)-1) (x:K) outside
  have dA : ρ (V*(V-1))≠0:=by
    rw [map_mul]
    exact mul_ne_zero nvbar n1bar
  have mA : (-(2*(V:K)-1)*((V:K)-2)/((V:K)*((V:K)-1)))∈T:=
    unit_quotient_mem T (-(2*V-1)*(V-2)) (V*(V-1)) dA
  have As : ResidueSmall T (headP1 (V:K)/headP0 (V:K)*(x:K)):=by
    rw [eA]
    exact integral_mul_small T mA xs
  have dB : ρ (V^2)≠0:=by
    rw [map_pow]
    exact pow_ne_zero _ nvbar
  have mB : (((V:K)-1)*((V:K)-2)/(V:K)^2)∈T:=
    unit_quotient_mem T ((V-1)*(V-2)) (V^2) dB
  have Bs : ResidueSmall T (2*headP2 (V:K)/headP0 (V:K)*(x:K)^2):=by
    rw [eB]
    exact integral_mul_small T mB (small_square T xs)
  have mD : (-2*((V:K)-1)^2/(V:K))∈T:=
    unit_quotient_mem T (-2*(V-1)^2) V nvbar
  have Ds : ResidueSmall T (4*headP2 (V:K)/headP1 (V:K)*(x:K)):=by
    rw [eD,show (-2:K)*((V:K)-1)^2/((V:K)*(2*(V:K)-1))*(x:K)=
        ((-2:K)*((V:K)-1)^2/(V:K))*((x:K)/(2*(V:K)-1)) by
          field_simp [nv,nc] <;> ring]
    exact integral_mul_small T mD rs
  exact generic_impossible_of_small_terms T x a b c4 c5 edge alpha delta (V:K) p
    nx np0 np1 As Bs Ds small na hp

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
