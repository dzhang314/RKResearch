module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearMiddlePivot
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The half-linear middle clocks are both integral units after
reciprocal scaling. The front clock uses exact common x² cancellation
of the two middle reads, while the rear clock is a unit cross ratio. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem half_linear_middle_clocks (T : ValuationSubring K) (x a b f g c e : T)
    (c4 c5 edge : K) (P : IntegralPencil T x c4 c5 edge)
    (R : IsLocalRing.ResidueField T) (nx : (x:K)≠0)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (a0 : IsLocalRing.residue T a=360) (b0 : IsLocalRing.residue T b=228)
    (right : 5*R=3)
    (left0 : P.l0=linearLeftBase x a b f g) (left1 : P.l1=linearLeftAlt x b c e)
    (r0 : P.r0.map (IsLocalRing.residue T)=e0)
    (r1 : P.r1.map (IsLocalRing.residue T)=halfLinearRightResidue R) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4≠0 ∧ IsLocalRing.residue T A5= -1 := by
  let ρ:=IsLocalRing.residue T
  have xs : ρ x=0:=small
  have l0 : P.l0.map ρ=e0:=by
    rw [left0]
    apply Head4.eq_fields
    all_goals simp [linearLeftBase,Head4.map,Head4.e0,xs]
  have l1 : P.l1.map ρ=e1:=by
    rw [left1]
    apply Head4.eq_fields
    all_goals simp [linearLeftAlt,Head4.map,Head4.e1,xs]
  obtain ⟨A5,v5,z5⟩:=half_linear_rear_clock T x c4 c5 edge P small hp l0 l1 r0
  obtain ⟨lam,Q,unit,qlive,m0,n0,z0,base,front⟩:=
    half_linear_pivot_data T x c4 c5 edge P R nx small hp right l0 l1 r0 r1
  rw [left0,left1] at m0 n0 z0
  rw [left0] at base front
  obtain ⟨E,C,en,ec⟩:=linear_middle_head_reads x lam a b c f g e Q unit m0 n0 z0 base
  let den:=(2*b-a)*Q.eval 3+x*E
  let num:=(4*b-3*a)*Q.eval 3+x*C
  obtain ⟨dunit,nunit⟩:=half_linear_front_units hp (ρ a) (ρ b) a0 b0
  have dlive : ρ den≠0:=by
    simp only [den,map_add,map_mul,map_sub,map_ofNat,xs,zero_mul,add_zero]
    exact mul_ne_zero dunit qlive
  have nlive : ρ num≠0:=by
    simp only [num,map_add,map_mul,map_sub,map_ofNat,xs,zero_mul,add_zero]
    exact mul_ne_zero nunit qlive
  obtain ⟨A4,v4,z4⟩:=integral_quotient_after_power T x
    (readPair (linearLeftBase x a b f g) Q).n
    (readPair (linearLeftBase x a b f g) Q).c den num ((x:K)*c4) 2 nx en ec front dlive
  refine ⟨A4,A5,v4,v5,?_,z5⟩
  rw [z4]
  exact div_ne_zero nlive dlive

variable [CharZero K]

theorem actual_half_linear_middle_clocks (T : ValuationSubring K)
    (x a b V W B R : T) (c4 c5 edge alpha delta : K)
    (D : LiftedChart T x a b (1-alpha))
    (family : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (V:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (a0 : IsLocalRing.residue T a=360) (bfront : IsLocalRing.residue T b=228)
    (center : 2*IsLocalRing.residue T V=1) (linear : 2*IsLocalRing.residue T W=1)
    (wval : (W:K)=(2*(V:K)-1)/(x:K))
    (hm : D.h.map T.subtype=simpleHead (x:K) (V:K))
    (rm : D.rh.map T.subtype=halfRhat (V:K) (W:K)) (rz : D.rz=D.h.shift)
    (h0 : D.h.map (IsLocalRing.residue T)=e0)
    (rh0 : D.rh.map (IsLocalRing.residue T)=⟨0,0,-6*IsLocalRing.residue T W,6⟩)
    (bv : (B:K)=1-alpha) (b0 : IsLocalRing.residue T B= -1)
    (eta : (x:K)^2*(R:K)=1-delta) (r0 : 5*IsLocalRing.residue T R=3)
    (jet : D.cofs.map (jetMap x 2)=
      cofactors (halfLinearCols (jetMap x 2 x) (jetMap x 2 a) (jetMap x 2 b))) :
    ∃ A4 A5 : T, (A4:K)=(x:K)*c4 ∧ (A5:K)=(x:K)*c5 ∧
      IsLocalRing.residue T A4≠0 ∧ IsLocalRing.residue T A5= -1 := by
  let ρ:=IsLocalRing.residue T
  have xs : ρ x=0:=small
  obtain ⟨P,f,g,c,e,l0,l1,p0,p1⟩:=half_linear_integral_pencil T x a b V W B R
    c4 c5 edge alpha delta D family nx small na hp center wval hm rm rz bv b0 eta jet
  have R0 : P.r0.map ρ=e0:=by
    rw [p0,positiveBase,Head4.map_comb,Head4.map_shift,h0]
    simp only [map_one,map_neg,xs,neg_zero]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.e0]
  have alt : -6*ρ W= -3:=by
    linear_combination -3*linear
  have shr : D.rz.map ρ=e1:=by rw [rz,Head4.map_shift,h0]; rfl
  have R1 : P.r1.map ρ=halfLinearRightResidue (ρ R):=by
    rw [p1,Head4.map_comb,map_one,rh0,alt,shr]
    apply Head4.eq_fields
    all_goals simp [Head4.comb,Head4.e1,halfLinearRightResidue]
  exact half_linear_middle_clocks T x a b f g c e c4 c5 edge P (ρ R)
    nx small hp a0 bfront r0 l0 l1 R0 R1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
