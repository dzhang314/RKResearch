module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentActualOrdinaryFamily
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentActualCenterIngress
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfCenterActual
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOneCenterDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroCenterDeck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Original strict-diagonal integrality at the prescribed 1031-place.
All three possible reciprocal centers are now excluded by their actual
normalized moment pencils and ordinary incidence. This is the
source-only clean, opposite-nonclean nine-edge profile, and the two
independent exact opposite-opening scale guards remain explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open DelayedRatio CubicReads

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_clean_gamma_mem_of_scales (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (n1 : F.u/g-1≠0) (n2 : F.u/g-2≠0)
    (T : ValuationSubring K) (U : T) (uvalue : (U:K)=F.t/g)
    (orientation : IsLocalRing.residue T U=559) (hp : (1031:IsLocalRing.ResidueField T)=0) :
    g∈T := by
  by_contra outside
  let ρ:=IsLocalRing.residue T
  let u:=F.t/g
  let v:=F.u/g
  have ht : g*u=F.t:=by unfold u;rw [mul_comm,div_mul_cancel₀ _ ng]
  have hv : g*v=F.u:=by unfold v;rw [mul_comm,div_mul_cancel₀ _ ng]
  have cleanK : u^2=1+2*u:=by
    unfold u
    unfold beta at clean
    linear_combination -clean
  obtain ⟨x,a,b,V,_xval,hx,small,ea,_eb,a0,b0,na,vvalue,centers,family⟩:=
    actual_reciprocal_center_ingress F o (F.ends o lo ng hd) ng u v ht hv cleanK n2
      T U uvalue orientation hp outside
  rw [←vvalue] at family
  have nx : (x:K)≠0:=reciprocal_ne_zero (x:K) g hx
  have vn : (V:K)≠0:=by
    rw [vvalue]
    exact div_ne_zero (F.ends o lo ng hd).live_rear ng
  have n1V : (V:K)-1≠0:=by rw [vvalue];exact n1
  have n2V : (V:K)-2≠0:=by rw [vvalue];exact n2
  have cleanT : U^2=1+2*U:=by
    apply Subtype.ext
    change (U:K)^2=1+2*(U:K)
    rw [uvalue]
    exact cleanK
  have dLive : 2+6*(U:K)≠0:=coe_ne_zero_of_residue_ne T (2+6*U)
    (by simpa [ρ,orientation,map_ofNat] using (residue_front_units hp).1)
  have frontT : a*(2+6*U)=2-4*U:=by
    apply Subtype.ext
    change (a:K)*(2+6*(U:K))=2-4*(U:K)
    rw [ea,show u=(U:K) from uvalue.symm,frontA]
    calc
      _=((2+6*(U:K))⁻¹*(2+6*(U:K)))*(2-4*(U:K)):=by ring
      _=_:=by rw [inv_mul_cancel₀ dLive,one_mul]
  have deck:=actual_ordinary_deck_family F o lo ng hd clean sourceOnly opposite T x U V hx uvalue vvalue
  rcases centers with zero|one|half
  · exact zero_center_impossible_of_deck T x U V a b _ _ _ _ _ family deck nx small na a0 b0 hp
      orientation cleanT frontT zero vn
  · exact one_center_impossible_of_deck T x U V a b _ _ _ _ _ family deck nx small na a0 hp orientation one n1V n2V
  · exact actual_half_center_impossible F o lo ng hd clean sourceOnly opposite T x U V hx uvalue vvalue
      small hp orientation half

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
