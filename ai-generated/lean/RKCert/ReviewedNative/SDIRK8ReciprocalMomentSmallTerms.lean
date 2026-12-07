module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOutsideRatios

@[expose] public section

/-! A zero-residue field element represented in the valuation ring.
The generic border needs the three scaled head terms to be small,
not the three unscaled rear coefficients to be integral. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

def ResidueSmall (T : ValuationSubring K) (z : K) : Prop :=
  ∃ r : T, (r:K)=z ∧ IsLocalRing.residue T r=0

theorem small_field_mem (T : ValuationSubring K) {z : K} (h : ResidueSmall T z) : z∈T := by
  obtain ⟨r,e,_⟩:=h
  rw [←e]
  exact r.property

theorem small_mul_integral (T : ValuationSubring K) {z y : K}
    (h : ResidueSmall T z) (hy : y∈T) : ResidueSmall T (z*y) := by
  obtain ⟨r,e,small⟩:=h
  let Y : T:=⟨y,hy⟩
  refine ⟨r*Y,?_,?_⟩
  · change (r:K)*y=z*y
    rw [e]
  · rw [map_mul,small,zero_mul]

theorem integral_mul_small (T : ValuationSubring K) {z y : K}
    (hy : y∈T) (h : ResidueSmall T z) : ResidueSmall T (y*z) := by
  rw [mul_comm]
  exact small_mul_integral T h hy

theorem small_square (T : ValuationSubring K) {z : K}
    (h : ResidueSmall T z) : ResidueSmall T (z^2) := by
  rw [pow_two]
  exact small_mul_integral T h (small_field_mem T h)

theorem small_ratio_inverse (T : ValuationSubring K) (y x : K)
    (outside : y/x∉T) : ResidueSmall T (x/y) := by
  obtain ⟨r,e,small⟩:=outside_reciprocal_small T (y/x) outside
  refine ⟨r,?_,small⟩
  rw [e,inv_div]

theorem generic_impossible_of_small_terms (T : ValuationSubring K) (x a b : T)
    (c4 c5 edge alpha delta v : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta v)
    (nx : (x:K)≠0) (np0 : headP0 v≠0) (np1 : headP1 v≠0)
    (Asmall : ResidueSmall T (headP1 v/headP0 v*(x:K)))
    (Bsmall : ResidueSmall T (2*headP2 v/headP0 v*(x:K)^2))
    (Dsmall : ResidueSmall T (4*headP2 v/headP1 v*(x:K)))
    (small : IsLocalRing.residue T x=0) (na : IsLocalRing.residue T a≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) : False := by
  obtain ⟨A,Aeq,A0⟩:=Asmall
  obtain ⟨B,Beq,B0⟩:=Bsmall
  obtain ⟨D,Deq,D0⟩:=Dsmall
  let h : Head4 T:=⟨1,A,B,0⟩
  let rh : Head4 T:=⟨0,0,1,D⟩
  have hm : h.map T.subtype=simpleHead (x:K) v:=by
    apply Head4.eq_fields
    all_goals simp [h,Head4.map,simpleHead,Aeq,Beq]
  have rm : rh.map T.subtype=simpleRhat (x:K) v:=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,simpleRhat,Deq]
  have pp:=p (headP0 v)⁻¹
  rw [normalize_simple_head (x:K) v np0,←hm] at pp
  have rem:=simple_remainder (x:K) v np0 np1
  rw [←hm,←rm] at rem
  have base : h.map (IsLocalRing.residue T)=e0:=by
    apply Head4.eq_fields
    all_goals simp [h,Head4.map,Head4.e0,A0,B0]
  have alt : rh.map (IsLocalRing.residue T)=⟨0,0,1,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,D0]
  exact integral_simple_pencil_impossible T x a b h rh c4 c5 edge alpha delta
    ((x:K)*(headP1 v/headP0 v)) pp rem nx (mul_ne_zero nx (div_ne_zero np1 np0))
    small na hp 1 one_ne_zero base alt

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
