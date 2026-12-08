module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalRootRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalKernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Common principal-power transport for both exceptional quadratics.
Newton produces an exact approximation modulo x² internally. The
already-existing Segre root is then compared by its unit derivative. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Polynomial PrincipalPower Head4

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

theorem zero_jet_head_map (f : R→+*S) (ct cq w : R) :
    (zeroHead (ct*w^2) (cq*w)).map f=zeroHead (f ct*(f w)^2) (f cq*f w) := by
  apply Head4.eq_fields
  all_goals simp [Head4.map,zeroHead]

theorem zero_jet_cofactors_map (f : R→+*S) (x a b ct cq j w : R) :
    (cofactors (zeroJetCols x a b ct cq j w)).map f=
      cofactors (zeroJetCols (f x) (f a) (f b) (f ct) (f cq) (f j) (f w)) := by
  have rh : (zeroRhat (cq*w)).map f=zeroRhat (f cq*f w):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRhat,map_ofNat]
  have rz : (zeroRz x j).map f=zeroRz (f x) (f j):=by
    apply Head4.eq_fields
    all_goals simp [Head4.map,zeroRz,map_ofNat]
  unfold zeroJetCols
  rw [map_cofactors,map_chartCols,zero_jet_head_map,rh,rz]

end Ring

variable {K : Type*} [Field K]

theorem zero_quadratic_approximation (T : ValuationSubring K) (x W n : T)
    (small : IsLocalRing.residue T x=0)
    (live : IsLocalRing.residue T n*(2*IsLocalRing.residue T W+1)≠0)
    (principal : x∣n*(W*(W+1))+1) :
    ∃ w0 c : T, W=w0+x*c ∧ IsLocalRing.residue T w0=IsLocalRing.residue T W ∧
      Near x 2 (n*(w0*(w0+1))+1) 0 := by
  let ρ:=IsLocalRing.residue T
  have dr : ρ (2*n*W+n)=ρ n*(2*ρ W+1):=by
    simp only [map_mul,map_add,map_ofNat]
    ring
  have unit : IsUnit (2*n*W+n):=residue_ne_isUnit T _ (by rw [dr];exact live)
  have app : x∣quad n n 1 W:=by
    simpa only [quad,pow_two,mul_add,mul_one] using principal
  obtain ⟨w0,c,wfit,nq⟩:=quadratic_newton n n 1 W x unit app
  have sx : ρ x=0 := small
  have eq:=congrArg ρ wfit
  simp only [map_add,map_mul,sx,zero_mul,add_zero] at eq
  refine ⟨w0,c,wfit,eq.symm,?_⟩
  simpa only [Near,sub_zero,quad,pow_two,mul_add,mul_one] using nq

theorem zero_candidate_jet_transport (T : ValuationSubring K) (x a b ct cq j W star : T)
    (same : IsLocalRing.residue T W=IsLocalRing.residue T star)
    (deriv : ((zeroPoly x a b ct cq j).map (IsLocalRing.residue T)).derivative.eval
      (IsLocalRing.residue T star)≠0)
    (root : (zeroPoly x a b ct cq j).eval W=0)
    (van : segre (cofactors (zeroJetCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b)
       (jetMap x 2 ct) (jetMap x 2 cq) (jetMap x 2 j) (jetMap x 2 star)))=0) :
    Near x 2 W star ∧
      (cofactors (zeroJetCols x a b ct cq j W)).map (jetMap x 2)=
      cofactors (zeroJetCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b)
       (jetMap x 2 ct) (jetMap x 2 cq) (jetMap x 2 j) (jetMap x 2 star)) := by
  let f:=jetMap x 2
  let P:=zeroPoly x a b ct cq j
  have v : f (P.eval star)=0:=by
    unfold P
    rw [zeroPoly_eval]
    change f (segre (cofactors (zeroJetCols x a b ct cq j star)))=0
    rw [map_segre,zero_jet_cofactors_map]
    exact van
  have pnear : Near x 2 (P.eval star) 0:=(near_iff_jet x 2 _ _).2 (by simpa only [map_zero] using v)
  have approx : x^2∣P.eval star:=by simpa only [Near,sub_zero] using pnear
  have near:=polynomial_near_of_simple_residue_root T P W star x 2 same deriv root approx
  refine ⟨near,?_⟩
  rw [zero_jet_cofactors_map,(near_iff_jet x 2 _ _).1 near]

theorem zero_jet_candidate_v (T : ValuationSubring K) (x V W w c d : T)
    (vfit : V=x*W) (wfit : W=w+x*c) :
    jetMap x 2 V=jetMap x 2 x*(jetMap x 2 w+jetMap x 2 x*jetMap x 2 d) := by
  let f:=jetMap x 2
  have nil : (f x)^2=0:=jet_power_zero x 2
  rw [vfit,wfit,map_mul,map_add,map_mul]
  change f x*(f w+f x*f c)=f x*(f w+f x*f d)
  linear_combination (f c-f d)*nil

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
