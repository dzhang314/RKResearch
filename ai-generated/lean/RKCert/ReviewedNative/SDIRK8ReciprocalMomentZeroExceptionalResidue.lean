module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroExceptionalRootRead
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroGenericBorderRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Both exceptional second cofactors are live by the already paid
generic border relations. The ratio and moment reads below use only
quadratic identities, not any new polynomial table. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open ZeroGuards Head4

section Field
variable {R : Type*} [Field R]

theorem zero_exception_second_ne (a t w : R) (hp : (1031:R)=0) (na : a≠0)
    (fit : 2*t=w^2) (root : 3*(w*(w+1))+1=0 ∨ 5*(w*(w+1))+1=0) :
    (cofactors (zeroBorderCols a t w)).k1≠0 := by
  let q:=cofactors (zeroBorderCols a t w)
  obtain ⟨first,_third,plane⟩:=zero_border_cofactor_reads a t w fit
  change 8*q.k0=(10752:R)^3*296352000*a*(2*w+1)*(3*(w*(w+1))+1)*(5*(w*(w+1))+1) at first
  have e : 8*q.k0=0:=by
    rcases root with A|B
    · simpa [A] using first
    · simpa [B] using first
  have n8 : (8:R)≠0:=zero_exception_constant_ne hp _ 129 1 (by norm_num)
  have q0 : q.k0=0:=(mul_eq_zero.mp e).resolve_left n8
  have guards : 2*w+1≠0 ∧ genericG (w*(w+1))≠0:=by
    rcases root with A|B
    · obtain ⟨u,_,g⟩:=zero_A_factor_guards w hp A
      exact ⟨(mul_ne_zero_iff.mp u).2,g⟩
    · obtain ⟨u,_,g⟩:=zero_B_factor_guards w hp B
      exact ⟨(mul_ne_zero_iff.mp u).2,g⟩
  have mass : (21168000:R)≠0:=zero_exception_constant_ne hp _ 702 14413129 (by norm_num)
  have live : -(10752:R)^3*21168000*a^2*(2*w+1)*genericG (w*(w+1))≠0:=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 3 (residue_zero_scale_ne hp).1)) mass)
      (pow_ne_zero _ na)) guards.1) guards.2
  intro gone
  have q1 : q.k1=0 := gone
  change planeR w*(8*q.k1)-a*planeP w*(8*q.k0)=
    -(10752:R)^3*21168000*a^2*(2*w+1)*genericG (w*(w+1)) at plane
  exact live (by simpa only [q0,q1,mul_zero,zero_mul,sub_zero] using plane.symm)

theorem zero_A_right_den (t w r : R) (hp : (1031:R)=0) (fit : 2*t=w^2)
    (root : 3*(w*(w+1))+1=0) (rfit : 12*r=2*w+1) :
    12*(t*w-r)=2*w+1 ∧ t*w-r≠0 := by
  have e : 12*(t*w-r)=2*w+1:=by linear_combination 6*w*fit+2*(w-1)*root-rfit
  have u : 2*w+1≠0:=(mul_ne_zero_iff.mp (zero_A_factor_guards w hp root).1).2
  exact ⟨e,fun gone=>u (by simpa only [gone,mul_zero] using e.symm)⟩

theorem zero_A_eta_residue (t w r eta : R) (hp : (1031:R)=0) (fit : 2*t=w^2)
    (root : 3*(w*(w+1))+1=0) (rfit : 12*r=2*w+1) (etaFit : eta*(t*w-r)=2*r) :
    eta=2 := by
  have den:=(zero_A_right_den t w r hp fit root rfit).1
  apply mul_right_cancel₀ (mul_ne_zero_iff.mp (zero_A_factor_guards w hp root).1).2
  linear_combination 12*etaFit-eta*den+2*rfit

theorem zero_B_u_squared (w : R) (root : 5*(w*(w+1))+1=0) : 5*(2*w+1)^2=1 := by
  linear_combination 4*root

theorem zero_B_right_den (t w r : R) (fit : 2*t=w^2)
    (root : 5*(w*(w+1))+1=0) (rfit : 60*r=3*(2*w+1)-2) :
    60*(t*w-r)=9*(2*w+1)-4 ∧ t*w-r≠0 := by
  have e : 60*(t*w-r)=9*(2*w+1)-4:=by
    linear_combination 30*w*fit+6*(w-1)*root-rfit
  have norm : 5*(9*(2*w+1)-4)*(9*(2*w+1)+4)=1:=by
    linear_combination 81*zero_B_u_squared w root
  refine ⟨e,?_⟩
  intro gone
  rw [gone,mul_zero] at e
  rw [←e,mul_zero,zero_mul] at norm
  exact zero_ne_one norm

theorem zero_B_eta_residue (t w r eta : R) (fit : 2*t=w^2)
    (root : 5*(w*(w+1))+1=0) (rfit : 60*r=3*(2*w+1)-2) (etaFit : eta*(t*w-r)=2*r) :
    eta= -26-60*(2*w+1) := by
  have den:=(zero_B_right_den t w r fit root rfit).1
  have norm : 5*(9*(2*w+1)-4)*(9*(2*w+1)+4)=1:=by
    linear_combination 81*zero_B_u_squared w root
  have live : 9*(2*w+1)-4≠0:=by
    intro gone
    rw [gone,mul_zero,zero_mul] at norm
    exact zero_ne_one norm
  have c : (-26-60*(2*w+1))*(9*(2*w+1)-4)=6*(2*w+1)-4:=by
    linear_combination -108*zero_B_u_squared w root
  apply mul_right_cancel₀ live
  linear_combination 60*etaFit-eta*den+2*rfit-c

theorem zero_B_last_units (w : R) (hp : (1031:R)=0) (root : 5*(w*(w+1))+1=0) :
    -27-60*(2*w+1)≠0 ∧ 3+(-27-60*(2*w+1))≠0 := by
  have e : (-27-60*(2*w+1))*(-27+60*(2*w+1))=9:=by
    linear_combination -720*zero_B_u_squared w root
  have f : (3+(-27-60*(2*w+1)))*(-24+60*(2*w+1))= -144:=by
    linear_combination -720*zero_B_u_squared w root
  have n9 : (9:R)≠0:=zero_exception_constant_ne hp _ 802 7 (by norm_num)
  have n144 : (144:R)≠0:=zero_exception_constant_ne hp _ 179 25 (by norm_num)
  constructor
  · intro gone
    rw [gone,zero_mul] at e
    exact n9 e.symm
  · intro gone
    rw [gone,zero_mul] at f
    exact neg_ne_zero.mpr n144 f.symm

end Field

variable {K : Type*} [Field K]

theorem zero_exception_actual_second_ne (T : ValuationSubring K) (x a b W t : T)
    (alpha : K) (D : LiftedChart T x a b (1-alpha))
    (small : IsLocalRing.residue T x=0) (na : IsLocalRing.residue T a≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (fit : 2*IsLocalRing.residue T t=(IsLocalRing.residue T W)^2)
    (root : 3*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0 ∨
      5*(IsLocalRing.residue T W*(IsLocalRing.residue T W+1))+1=0)
    (h0 : D.h.map (IsLocalRing.residue T)=⟨IsLocalRing.residue T t,IsLocalRing.residue T W,1,0⟩)
    (rh0 : D.rh.map (IsLocalRing.residue T)=⟨0,0,IsLocalRing.residue T W,2⟩)
    (rz0 : D.rz.map (IsLocalRing.residue T)=⟨-1,0,0,0⟩) :
    IsLocalRing.residue T D.cofs.k1≠0 := by
  let ρ:=IsLocalRing.residue T
  have sx : ρ x=0 := small
  have H0 : D.h.map ρ=⟨ρ t,ρ W,1,0⟩ := h0
  have RH0 : D.rh.map ρ=⟨0,0,ρ W,2⟩ := rh0
  have RZ0 : D.rz.map ρ=⟨-1,0,0,0⟩ := rz0
  have cm : D.cofs.map ρ=cofactors (zeroBorderCols (ρ a) (ρ t) (ρ W)):=by
    simp only [LiftedChart.cofs,LiftedChart.cols,map_cofactors,map_chartCols,
      sx,H0,RH0,RZ0,chartCols_at_zero,zeroBorderCols]
  have c1 : ρ D.cofs.k1=(cofactors (zeroBorderCols (ρ a) (ρ t) (ρ W))).k1:=congrArg FourScalars.k1 cm
  rw [c1]
  exact zero_exception_second_ne (ρ a) (ρ t) (ρ W) hp na fit root

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
