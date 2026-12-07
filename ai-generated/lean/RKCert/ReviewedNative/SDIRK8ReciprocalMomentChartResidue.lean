module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentNaturality
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentGenericBorder
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOneBorder
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentZeroBorder
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Common reduction of the actual normalized chart pencil through
any ring map. The three initial root equations are valid over every
characteristic-1031 residue-field extension, not just the prime field.
No valuation ring or original-tableau hypothesis is assumed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem map_positiveBase (f : R→+*S) (x : R) (h : Head4 R) :
    (positiveBase x h).map f=positiveBase (f x) (h.map f) := by
  simp [positiveBase,Head4.map_comb,Head4.map_shift]

private theorem map_frontHead (f : R→+*S) (x a b : R) :
    (frontHead x a b).map f=frontHead (f x) (f a) (f b) := by
  simp [frontHead,Head4.map]

private theorem map_leftStar (f : R→+*S) (x a b : R) :
    (leftStar x a b).map f=leftStar (f x) (f a) (f b) := by
  simp [leftStar,Head4.map, map_ofNat]

theorem map_chartCols (f : R→+*S) (x a b : R) (h rh rz : Head4 R) :
    (chartCols x a b h rh rz).map f=
      chartCols (f x) (f a) (f b) (h.map f) (rh.map f) (rz.map f) := by
  simp only [chartCols,map_zColumns,map_positiveBase,map_frontHead,map_leftStar,Head4.map_shift]

theorem map_chart_segre (f : R→+*S) (x a b : R) (h rh rz : Head4 R) :
    f (segre (cofactors (chartCols x a b h rh rz)))=
      segre (cofactors (chartCols (f x) (f a) (f b) (h.map f) (rh.map f) (rz.map f))) := by
  rw [map_segre,map_cofactors,map_chartCols]

theorem chart_residue_vanishing (f : R→+*S) {x a b : R} {h rh rz : Head4 R}
    (van : segre (cofactors (chartCols x a b h rh rz))=0) (hx : f x=0) :
    segre (cofactors (zColumns 0 e0 ⟨0,0,f a,0⟩ e1 (h.map f) (rh.map f) (rz.map f)))=0 := by
  have e:=congrArg f van
  rw [map_zero,map_chart_segre,hx,chartCols_at_zero] at e
  exact e

private theorem nonzero_mod1031 [Nontrivial R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+(1031:R)*q) : n≠0 := by
  intro z
  rw [z,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

theorem residue_mass_ne [Nontrivial R] (hp : (1031:R)=0) : (40320:R)≠0 :=
  nonzero_mod1031 hp 40320 483 18889 (by norm_num)

theorem residue_one_scale_ne [Nontrivial R] (hp : (1031:R)=0) : (16:R)^2*120≠0 :=
  nonzero_mod1031 hp _ 54 1609 (by norm_num)

theorem residue_zero_scale_ne [Nontrivial R] (hp : (1031:R)=0) :
    (10752:R)≠0 ∧ (995742720000:R)≠0 :=
  ⟨nonzero_mod1031 hp _ 7 73 (by norm_num),
    nonzero_mod1031 hp _ 917 885641197129 (by norm_num)⟩

/-- These three literal values pay the clean front denominator and both
normalized left coefficients at the oriented residue 559. -/
theorem residue_front_units [Nontrivial R] (hp : (1031:R)=0) :
    (2+6*(559:R))≠0 ∧ (2-4*(559:R))≠0 ∧ (4*(559:R)-8)≠0 :=
  ⟨nonzero_mod1031 hp _ 933 3037 (by norm_num),
    nonzero_mod1031 hp _ 1025 (-2221) (by norm_num),
    nonzero_mod1031 hp _ 913 1973 (by norm_num)⟩

section Domain
variable [IsDomain S]

theorem generic_chart_residue_impossible (f : R→+*S) {x a b : R} {h rh rz : Head4 R}
    (van : segre (cofactors (chartCols x a b h rh rz))=0) (hx : f x=0)
    (ha : f a≠0) (hp : (1031:S)=0) (c : S) (hc : c≠0)
    (base : h.map f=e0) (alt : rh.map f=⟨0,0,c,0⟩) (shifted : rz.map f=e1) :
    False := by
  have e : segre (cofactors (genericBorderCols (f a) c))=0:=by
    simpa only [genericBorderCols,base,alt,shifted] using chart_residue_vanishing f van hx
  exact generic_border_ne (f a) c ha hc (residue_mass_ne hp) e

theorem half_chart_residue_root (f : R→+*S) {x a b : R} {h rh rz : Head4 R}
    (van : segre (cofactors (chartCols x a b h rh rz))=0) (hx : f x=0)
    (ha : f a≠0) (hp : (1031:S)=0) (w : S)
    (base : h.map f=e0) (alt : rh.map f=⟨0,0,-6*w,6⟩) (shifted : rz.map f=e1) :
    (2*w-1)*((56*w-28)^2+3)=0 := by
  have e : segre (cofactors (halfBorderCols (f a) w))=0:=by
    simpa only [halfBorderCols,base,alt,shifted] using chart_residue_vanishing f van hx
  have fac:=half_border_segre (f a) w
  rw [e,mul_zero] at fac
  have pref : -(40320:S)^12*(f a)^3≠0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (residue_mass_ne hp))) (pow_ne_zero _ ha)
  have eq : (-(40320:S)^12*(f a)^3)*((2*w-1)*((56*w-28)^2+3))=0:=by
    simpa only [mul_assoc] using fac.symm
  exact (mul_eq_zero.mp eq).resolve_left pref

theorem one_chart_residue_root (f : R→+*S) {x a b : R} {h rh rz : Head4 R}
    (van : segre (cofactors (chartCols x a b h rh rz))=0) (hx : f x=0)
    (ha : f a≠0) (hp : (1031:S)=0) (w : S)
    (base : h.map f=⟨w,1,0,0⟩) (alt : rh.map f=e2) (shifted : rz.map f=⟨-1,0,0,0⟩) :
    (2*w+1)*((8*w+4)^2-5)=0 := by
  have e : segre (cofactors (oneBorderCols (f a) w))=0:=by
    simpa only [oneBorderCols,base,alt,shifted] using chart_residue_vanishing f van hx
  have fac:=one_border_segre (f a) w
  rw [e,mul_zero] at fac
  have pref : (16:S)^2*120*(40320:S)^12*(f a)^3≠0 :=
    mul_ne_zero (mul_ne_zero (residue_one_scale_ne hp) (pow_ne_zero _ (residue_mass_ne hp)))
      (pow_ne_zero _ ha)
  have eq : ((16:S)^2*120*(40320:S)^12*(f a)^3)*((2*w+1)*((8*w+4)^2-5))=0:=by
    simpa only [mul_assoc] using fac.symm
  exact (mul_eq_zero.mp eq).resolve_left pref

theorem zero_chart_residue_root (f : R→+*S) {x a b : R} {h rh rz : Head4 R}
    (van : segre (cofactors (chartCols x a b h rh rz))=0) (hx : f x=0)
    (ha : f a≠0) (hp : (1031:S)=0) (t w : S) (relation : 2*t=w^2)
    (base : h.map f=⟨t,w,1,0⟩) (alt : rh.map f=⟨0,0,w,2⟩) (shifted : rz.map f=⟨-1,0,0,0⟩) :
    (3*(w*(w+1))+1)*(5*(w*(w+1))+1)*ZeroGuards.genericG (w*(w+1))=0 := by
  have e : segre (cofactors (zeroBorderCols (f a) t w))=0:=by
    simpa only [zeroBorderCols,base,alt,shifted] using chart_residue_vanishing f van hx
  have fac:=zero_border_segre (f a) t w relation
  rw [e,mul_zero] at fac
  have ns:=residue_zero_scale_ne hp
  have pref : (10752:S)^6*(f a)^3*995742720000≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ ns.1) (pow_ne_zero _ ha)) ns.2
  have eq : ((10752:S)^6*(f a)^3*995742720000)*
      ((3*(w*(w+1))+1)*(5*(w*(w+1))+1)*ZeroGuards.genericG (w*(w+1)))=0:=by
    simpa only [mul_assoc] using fac.symm
  exact (mul_eq_zero.mp eq).resolve_left pref

end Domain
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
