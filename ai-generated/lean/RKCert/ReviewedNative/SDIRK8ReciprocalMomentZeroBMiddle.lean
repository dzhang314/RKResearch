module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBPivot
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentLinearMiddleShapes
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact B-factor front clock cancellation: after the same supported
left normalization, the front E and C reads share x² and a unit
fourth right moment. The rear clock has the explicit quadratic value. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem zero_B_middle_clocks (T : ValuationSubring K) (x a b t W R f g c e : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (a0 : IsLocalRing.residue T a=360) (b0 : IsLocalRing.residue T b=228)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (root : 5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (right : 60*IsLocalRing.residue T R=3*(2*IsLocalRing.residue T W+1)-2)
    (left0 : P.l0=linearLeftBase x a b f g) (left1 : P.l1=linearLeftAlt x b c e)
    (r0 : P.r0.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (r1 : P.r1.map (IsLocalRing.residue T)=⟨-IsLocalRing.residue T R,0,IsLocalRing.residue T W,2⟩) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4≠0 ∧ IsLocalRing.residue T A5= -27-60*(2*IsLocalRing.residue T W+1) := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  have l0 : P.l0.map ρ=e0:=by
    rw [left0]
    apply Head4.eq_fields
    all_goals simp [linearLeftBase,Head4.map,Head4.e0,sx,map_ofNat]
  have l1 : P.l1.map ρ=e1:=by
    rw [left1]
    apply Head4.eq_fields
    all_goals simp [linearLeftAlt,Head4.map,Head4.e1,sx,map_ofNat]
  obtain ⟨A5,v5,z5⟩:=zero_B_rear_clock T x t W c4 c5 edge P small hp fit root l0 l1 r0
  obtain ⟨lam,Q,unit,qlive,m0,n0,z0,base,front⟩:=
    zero_B_pivot_data T x t W R c4 c5 edge P nx small hp fit root right l0 l1 r0 r1
  rw [left0,left1] at m0 n0 z0
  rw [left0] at base front
  obtain ⟨E,C,en,ec⟩:=linear_middle_head_reads x lam a b c f g e Q unit m0 n0 z0 base
  let den:=(2*b-a)*Q.eval 3+x*E
  let num:=(4*b-3*a)*Q.eval 3+x*C
  obtain ⟨dunit,nunit⟩:=half_linear_front_units hp (ρ a) (ρ b) a0 b0
  have dlive : ρ den≠0:=by
    simp only [den,map_add,map_mul,map_sub,map_ofNat,sx,zero_mul,add_zero]
    exact mul_ne_zero dunit qlive
  have nlive : ρ num≠0:=by
    simp only [num,map_add,map_mul,map_sub,map_ofNat,sx,zero_mul,add_zero]
    exact mul_ne_zero nunit qlive
  obtain ⟨A4,v4,z4⟩:=integral_quotient_after_power T x
    (readPair (linearLeftBase x a b f g) Q).n
    (readPair (linearLeftBase x a b f g) Q).c den num ((x:K)*c4) 2 nx en ec front dlive
  refine ⟨A4,A5,v4,v5,?_,z5⟩
  rw [z4]
  exact div_ne_zero nlive dlive

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
