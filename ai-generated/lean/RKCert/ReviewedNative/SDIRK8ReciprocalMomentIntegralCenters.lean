module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOutsideRatios
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! For integral opposite opening, the same generic border excludes
all residues except 0,1,1/2. The ratio 4p2/p1 cancels the exact
v-2 factor, so residue 2 is covered under only v≠2 in the field. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {K : Type*} [Field K]

theorem integral_rear_noncenter_ratios (T : ValuationSubring K) (v : T)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (nz : IsLocalRing.residue T v≠0) (n1 : IsLocalRing.residue T v≠1)
    (nh : 2*IsLocalRing.residue T v≠1) (n2 : (v:K)-2≠0) :
    headP0 (v:K)≠0 ∧ headP1 (v:K)≠0 ∧ headP1 (v:K)/headP0 (v:K)∈T ∧
      2*headP2 (v:K)/headP0 (v:K)∈T ∧ 4*headP2 (v:K)/headP1 (v:K)∈T := by
  let p0 : T:=2*v^2*(v-1)
  let p1 : T:=-2*v*(2*v-1)*(v-2)
  let p2 : T:=(v-1)^2*(v-2)
  have two:=residue_two_ne hp
  have twoT : IsLocalRing.residue T (2:T)≠0:=by rw [map_ofNat]; exact two
  have r1 : IsLocalRing.residue T (v-1)≠0:=by
    intro z
    apply n1
    exact sub_eq_zero.mp (by simpa only [map_sub,map_mul,map_ofNat,map_one] using z)
  have rh : IsLocalRing.residue T (2*v-1)≠0:=by
    intro z
    apply nh
    exact sub_eq_zero.mp (by simpa only [map_sub,map_mul,map_ofNat,map_one] using z)
  have np0r : IsLocalRing.residue T p0≠0:=by
    change IsLocalRing.residue T (2*v^2*(v-1)) ≠ 0
    rw [map_mul,map_mul,map_pow,map_ofNat]
    exact mul_ne_zero (mul_ne_zero two (pow_ne_zero 2 nz)) r1
  have ntwoK : (2:K)≠0:=coe_ne_zero_of_residue_ne T (2:T) twoT
  have nv : (v:K)≠0:=coe_ne_zero_of_residue_ne T v nz
  have nhK : 2*(v:K)-1≠0:=coe_ne_zero_of_residue_ne T (2*v-1) rh
  have np1 : headP1 (v:K)≠0:=by
    unfold headP1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ntwoK) nv) nhK) n2
  have q0 : headP0 (v:K)=(p0:K):=rfl
  have q1 : headP1 (v:K)=(p1:K):=rfl
  have q2 : headP2 (v:K)=(p2:K):=rfl
  refine ⟨?_,np1,?_,?_,?_⟩
  · rw [q0]
    exact coe_ne_zero_of_residue_ne T p0 np0r
  · rw [q1,q0]
    exact unit_quotient_mem T p1 p0 np0r
  · rw [q2,q0]
    exact unit_quotient_mem T (2*p2) p0 np0r
  · have e : 4*headP2 (v:K)/headP1 (v:K)=
        ((-2:K)*((v:K)-1)^2)/((v:K)*(2*(v:K)-1)):=by
      unfold headP2 headP1
      field_simp [nv,nhK,n2,ntwoK] <;> ring
    have den : IsLocalRing.residue T (v*(2*v-1))≠0:=by
      rw [map_mul]
      exact mul_ne_zero nz rh
    rw [e]
    exact unit_quotient_mem T (-2*(v-1)^2) (v*(2*v-1)) den

theorem rear_family_v_centers (T : ValuationSubring K) (x a b v : T)
    (c4 c5 edge alpha delta : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta (v:K))
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (n2 : (v:K)-2≠0) :
    IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
      2*IsLocalRing.residue T v=1 := by
  by_cases c0 : IsLocalRing.residue T v=0
  · exact Or.inl c0
  by_cases c1 : IsLocalRing.residue T v=1
  · exact Or.inr (Or.inl c1)
  by_cases ch : 2*IsLocalRing.residue T v=1
  · exact Or.inr (Or.inr ch)
  obtain ⟨np0,np1,A,B,D⟩:=integral_rear_noncenter_ratios T v hp c0 c1 ch n2
  exact False.elim (generic_impossible_of_rear_ratios T x a b c4 c5 edge alpha delta (v:K) p
    nx np0 np1 A B D small na hp)

/-- The entire first residue selection is now direct finite moment
algebra. The only remaining exact rear guard is v≠2. -/
theorem rear_family_integral_centers (T : ValuationSubring K) (x a b : T)
    (c4 c5 edge alpha delta v : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta v)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (na : IsLocalRing.residue T a≠0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (n2 : v-2≠0) :
    ∃ V : T, (V:K)=v ∧ (IsLocalRing.residue T V=0 ∨ IsLocalRing.residue T V=1 ∨
      2*IsLocalRing.residue T V=1) := by
  let V : T:=⟨v,rear_family_v_mem T x a b c4 c5 edge alpha delta v p nx small na hp⟩
  exact ⟨V,rfl,rear_family_v_centers T x a b V c4 c5 edge alpha delta p nx small na hp n2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
