module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentParameterHeads

@[expose] public section

/-! A field-level family of actual reciprocal pencils with arbitrary
common rear normalization. Generic border exclusion needs only three
integral scalar ratios, not the value of an original middle clock. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

def RealizedRearFamily (x a b c4 c5 edge alpha delta v : K) : Prop :=
  ∀ kr : K, Realized x c4 c5 edge (positiveBase x (frontHead x a b))
    (leftShift alpha (frontHead x a b))
    (positiveBase x (scaleHead kr (signedHead x v)))
    (rightShift delta (scaleHead kr (signedHead x v)))

/-- Pay the two normalized integral heads from just the three rational
rear coefficients. The alternate's scale is kept nonzero in K, even
if it is not a unit of the valuation ring. -/
theorem generic_impossible_of_rear_ratios (T : ValuationSubring K) (x a b : T)
    (c4 c5 edge alpha delta v : K)
    (p : RealizedRearFamily (x:K) (a:K) (b:K) c4 c5 edge alpha delta v)
    (nx : (x:K)≠0) (np0 : headP0 v≠0) (np1 : headP1 v≠0)
    (Ain : headP1 v/headP0 v∈T)
    (Bin : 2*headP2 v/headP0 v∈T)
    (Din : 4*headP2 v/headP1 v∈T)
    (small : IsLocalRing.residue T x=0) (na : IsLocalRing.residue T a≠0)
    (characteristic : (1031:IsLocalRing.ResidueField T)=0) : False := by
  let A : T:=⟨headP1 v/headP0 v,Ain⟩
  let B : T:=⟨2*headP2 v/headP0 v,Bin⟩
  let D : T:=⟨4*headP2 v/headP1 v,Din⟩
  let h : Head4 T:=⟨1,A*x,B*x^2,0⟩
  let rh : Head4 T:=⟨0,0,1,D*x⟩
  have hm : h.map T.subtype=simpleHead (x:K) v:=by
    apply Head4.eq_fields
    all_goals simp [h,A,B,Head4.map,simpleHead]
  have rm : rh.map T.subtype=simpleRhat (x:K) v:=by
    apply Head4.eq_fields
    all_goals simp [rh,D,Head4.map,simpleRhat]
  have pp:=p (headP0 v)⁻¹
  rw [normalize_simple_head (x:K) v np0,←hm] at pp
  have rem:=simple_remainder (x:K) v np0 np1
  rw [←hm,←rm] at rem
  have base : h.map (IsLocalRing.residue T)=e0:=by
    apply Head4.eq_fields
    all_goals simp [h,Head4.map,Head4.e0,small]
  have alt : rh.map (IsLocalRing.residue T)=⟨0,0,1,0⟩:=by
    apply Head4.eq_fields
    all_goals simp [rh,Head4.map,small]
  exact integral_simple_pencil_impossible T x a b h rh c4 c5 edge alpha delta
    ((x:K)*(headP1 v/headP0 v)) pp rem nx
    (mul_ne_zero nx (div_ne_zero np1 np0)) small na characteristic 1 one_ne_zero base alt

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
