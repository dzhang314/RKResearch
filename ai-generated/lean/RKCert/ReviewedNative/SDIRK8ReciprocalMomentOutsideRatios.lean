module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentRearFamily
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Off the valuation ring the normalized signed rear head has
leading coefficients 2,-4,1 after dividing by v³. Hence all three
generic-chart ratios are integral and the generic border excludes
the entire nonintegral-v case. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

theorem residue_two_ne {R : Type*} [CommRing R] [Nontrivial R]
    (hp : (1031:R)=0) : (2:R)≠0 := by
  have e : (2:R)*516=1+1031:=by norm_num
  intro z
  rw [z,zero_mul,hp,add_zero] at e
  exact zero_ne_one e

theorem unit_quotient_mem (T : ValuationSubring K) (a b : T)
    (h : IsLocalRing.residue T b≠0) : (a:K)/(b:K)∈T := by
  rw [←coe_unitQuotient T a b h]
  exact (unitQuotient T a b h).property

private theorem common_factor_rear_ratios (T : ValuationSubring K) (v d : K) (nd : d≠0)
    (p0 p1 p2 : T)
    (e0 : headP0 v=d*(p0:K)) (e1 : headP1 v=d*(p1:K)) (e2 : headP2 v=d*(p2:K))
    (n0 : IsLocalRing.residue T p0≠0) (n1 : IsLocalRing.residue T p1≠0) :
    headP0 v≠0 ∧ headP1 v≠0 ∧ headP1 v/headP0 v∈T ∧
      2*headP2 v/headP0 v∈T ∧ 4*headP2 v/headP1 v∈T := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e0]
    exact mul_ne_zero nd (coe_ne_zero_of_residue_ne T p0 n0)
  · rw [e1]
    exact mul_ne_zero nd (coe_ne_zero_of_residue_ne T p1 n1)
  · rw [e1,e0,mul_div_mul_left _ _ nd]
    exact unit_quotient_mem T p1 p0 n0
  · rw [e2,e0,show 2*(d*(p2:K))=d*(2*(p2:K)) by ring,mul_div_mul_left _ _ nd]
    exact unit_quotient_mem T (2*p2) p0 n0
  · rw [e2,e1,show 4*(d*(p2:K))=d*(4*(p2:K)) by ring,mul_div_mul_left _ _ nd]
    exact unit_quotient_mem T (4*p2) p1 n1

theorem outside_rear_ratios (T : ValuationSubring K) (v : K) (outside : v∉T)
    (hp : (1031:IsLocalRing.ResidueField T)=0) :
    headP0 v≠0 ∧ headP1 v≠0 ∧ headP1 v/headP0 v∈T ∧
      2*headP2 v/headP0 v∈T ∧ 4*headP2 v/headP1 v∈T := by
  obtain ⟨y,hy,small⟩:=outside_reciprocal_small T v outside
  have nv : v≠0:=by
    intro z
    apply outside
    rw [z]
    exact T.zero_mem
  have yv : v*(y:K)=1:=by rw [hy,mul_inv_cancel₀ nv]
  let p0 : T:=2*(1-y)
  let p1 : T:=-2*(2-y)*(1-2*y)
  let p2 : T:=(1-y)^2*(1-2*y)
  have a : v*(1-(y:K))=v-1:=by linear_combination -yv
  have b : v*(2-(y:K))=2*v-1:=by linear_combination -yv
  have c : v*(1-2*(y:K))=v-2:=by linear_combination -2*yv
  have e0 : headP0 v=v^3*(p0:K):=by
    change 2*v^2*(v-1)=v^3*(2*(1-(y:K)))
    rw [←a]
    ring
  have e1 : headP1 v=v^3*(p1:K):=by
    change -2*v*(2*v-1)*(v-2)=v^3*(-2*(2-(y:K))*(1-2*(y:K)))
    rw [←b,←c]
    ring
  have e2 : headP2 v=v^3*(p2:K):=by
    change (v-1)^2*(v-2)=v^3*((1-(y:K))^2*(1-2*(y:K)))
    rw [←a,←c]
    ring
  have two := residue_two_ne hp
  have n0 : IsLocalRing.residue T p0≠0:=by
    change IsLocalRing.residue T (2 * (1-y)) ≠ 0
    rw [map_mul,map_sub,map_one,small,sub_zero,mul_one,map_ofNat]
    exact two
  have n1 : IsLocalRing.residue T p1≠0:=by
    have r : IsLocalRing.residue T p1=-(2:IsLocalRing.ResidueField T)*2:=by
      simp [p1,small,map_ofNat]
    rw [r]
    exact mul_ne_zero (neg_ne_zero.mpr two) two
  exact common_factor_rear_ratios T v (v^3) (pow_ne_zero _ nv) p0 p1 p2 e0 e1 e2 n0 n1

/-- The original opposite opening is integral already from the small
generic border; no large clock tensor or projection is needed. -/
theorem rear_family_v_mem (T : ValuationSubring K) (x a b : T)
    (c4 c5 edge alpha delta v : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta v)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0) : v∈T := by
  by_contra outside
  obtain ⟨np0,np1,A,B,D⟩:=outside_rear_ratios T v outside hp
  exact generic_impossible_of_rear_ratios T x a b c4 c5 edge alpha delta v p
    nx np0 np1 A B D small na hp

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
