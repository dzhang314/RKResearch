module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartBasis
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentChartResidue
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

/-! Transport the normalized field pencil into an arbitrary valuation
subring, without any archive polynomial, algebraicity or discrete
valuation assumption. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem outside_reciprocal_small (T : ValuationSubring K) (y : K) (outside : y∉T) :
    ∃ r : T, (r:K)=y⁻¹ ∧ IsLocalRing.residue T r=0 := by
  have small : y⁻¹∈T.nonunits:=T.inv_mem_nonunits_iff.mpr (Or.inr outside)
  obtain ⟨mem,vanish⟩:=
    (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A:=T)).mp small
  exact ⟨⟨y⁻¹,mem⟩,rfl,(IsLocalRing.residue_eq_zero_iff _).2 vanish⟩

theorem coe_ne_zero_of_residue_ne (T : ValuationSubring K) (a : T)
    (h : IsLocalRing.residue T a≠0) : (a:K)≠0 := by
  intro z
  have hz : a=0:=Subtype.ext z
  exact h (by rw [hz,map_zero])

theorem unit_reciprocal_mem (T : ValuationSubring K) (a : T)
    (h : IsLocalRing.residue T a≠0) : (a:K)⁻¹∈T := by
  by_contra absent
  have nonunit : (a:K)∈T.nonunits:=T.mem_nonunits_iff_or.mpr (Or.inr absent)
  exact h ((IsLocalRing.residue_eq_zero_iff _).2
    ((ValuationSubring.coe_mem_nonunits_iff (A:=T)).mp nonunit))

noncomputable def unitReciprocal (T : ValuationSubring K) (a : T)
    (h : IsLocalRing.residue T a≠0) : T :=
  ⟨(a:K)⁻¹,unit_reciprocal_mem T a h⟩

theorem coe_unitReciprocal (T : ValuationSubring K) (a : T)
    (h : IsLocalRing.residue T a≠0) : (unitReciprocal T a h:K)=(a:K)⁻¹ := rfl

theorem residue_unitReciprocal (T : ValuationSubring K) (a : T)
    (h : IsLocalRing.residue T a≠0) :
    IsLocalRing.residue T (unitReciprocal T a h)=(IsLocalRing.residue T a)⁻¹ := by
  have prod : a*unitReciprocal T a h=1:=by
    apply Subtype.ext
    exact mul_inv_cancel₀ (coe_ne_zero_of_residue_ne T a h)
  have e:=congrArg (IsLocalRing.residue T) prod
  rw [map_mul,map_one] at e
  apply mul_left_cancel₀ h
  rw [e,mul_inv_cancel₀ h]

noncomputable def unitQuotient (T : ValuationSubring K) (a b : T)
    (h : IsLocalRing.residue T b≠0) : T :=
  a*unitReciprocal T b h

theorem coe_unitQuotient (T : ValuationSubring K) (a b : T)
    (h : IsLocalRing.residue T b≠0) :
    (unitQuotient T a b h:K)=(a:K)/(b:K) := by
  change (a:K)*(b:K)⁻¹=(a:K)/(b:K)
  rw [div_eq_mul_inv]

theorem residue_unitQuotient (T : ValuationSubring K) (a b : T)
    (h : IsLocalRing.residue T b≠0) :
    IsLocalRing.residue T (unitQuotient T a b h)=
      IsLocalRing.residue T a/IsLocalRing.residue T b := by
  rw [unitQuotient,map_mul,residue_unitReciprocal,div_eq_mul_inv]

/-- Only the four chart heads and left parameters must be integral.
The physical fourth and middle clocks, as well as both right kernel
coefficients, are still allowed to be arbitrary field elements. -/
theorem field_kernel_pays_integral_segre (T : ValuationSubring K) (x a b : T)
    (h rh rz : Head4 T) (beta lam nu : K)
    (ker : Kernel (chartCols (x:K) (a:K) (b:K) (h.map T.subtype)
      (rh.map T.subtype) (rz.map T.subtype)) (physicalKernel (x:K) beta lam nu))
    (nx : (x:K)≠0) (live : lam≠0 ∨ nu≠0) :
    segre (cofactors (chartCols x a b h rh rz))=0 := by
  have van:=physical_segre ker nx live
  apply Subtype.ext
  change T.subtype (segre (cofactors (chartCols x a b h rh rz)))=0
  rw [map_chart_segre]
  exact van

/-- The generic border is impossible for any realized pencil with
normalized integral base z and a nonzero E² alternate at reciprocal
zero. Nothing about the valuation of the actual right scale or fourth
clocks is required. -/
theorem integral_simple_pencil_impossible (T : ValuationSubring K) (x a b : T)
    (h rh : Head4 T) (c4 c5 edge alpha delta lam : K)
    (p : Realized (x:K) c4 c5 edge (positiveBase (x:K) (frontHead (x:K) (a:K) (b:K)))
      (leftShift alpha (frontHead (x:K) (a:K) (b:K)))
      (positiveBase (x:K) (h.map T.subtype)) (rightShift delta (h.map T.subtype)))
    (rem : rightRemainder (h.map T.subtype)=scaleHead lam (rh.map T.subtype))
    (nx : (x:K)≠0) (nlam : lam≠0)
    (small : IsLocalRing.residue T x=0) (na : IsLocalRing.residue T a≠0)
    (characteristic : (1031:IsLocalRing.ResidueField T)=0)
    (c : IsLocalRing.ResidueField T) (nc : c≠0)
    (base : h.map (IsLocalRing.residue T)=e0)
    (alt : rh.map (IsLocalRing.residue T)=⟨0,0,c,0⟩) : False := by
  have ker : Kernel (chartCols (x:K) (a:K) (b:K) (h.map T.subtype)
      (rh.map T.subtype) (h.shift.map T.subtype))
      (physicalKernel (x:K) (1-alpha) lam (1-delta)):=by
    rw [Head4.map_shift]
    exact simple_chart_kernel p rem nx
  have van:=field_kernel_pays_integral_segre T x a b h rh h.shift
    (1-alpha) lam (1-delta) ker nx (Or.inl nlam)
  have sh : h.shift.map (IsLocalRing.residue T)=e1:=by
    rw [Head4.map_shift,base]
    rfl
  exact generic_chart_residue_impossible (IsLocalRing.residue T) van small na characteristic
    c nc base alt sh

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
