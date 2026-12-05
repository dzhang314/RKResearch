module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

/-! A root of a polynomial over a valuation ring is integral
when its leading coefficient is a unit. A unit trailing
coefficient gives the reciprocal integrality without materializing
any strict deflation by a power of the variable. -/
namespace RKResearch.Certified.ValuationUnitRoots
open Polynomial

variable {K : Type*} [Field K]

theorem unit_leading_root_mem (T : ValuationSubring K) (p : T[X])
    (leading : IsUnit p.leadingCoeff) (x : K) (root : p.eval₂ T.subtype x=0) :
    x∈T := by
  let a:=leading.unit
  let q:=C (↑a⁻¹:T)*p
  have monic : q.Monic := by
    change (C (↑a⁻¹:T)*p).leadingCoeff=1
    rw [leadingCoeff_mul,leadingCoeff_C,←leading.unit_spec]
    exact Units.inv_mul a
  have integral : IsIntegral T x := ⟨q,monic,by
    change q.eval₂ T.subtype x=0
    simp only [q,eval₂_mul,eval₂_C,root,mul_zero]⟩
  exact (Subring.isIntegrallyClosed_iff (S:=T)).mp inferInstance integral

theorem unit_end_root_mem_inv (T : ValuationSubring K) (p : T[X])
    (leading : IsUnit p.leadingCoeff) (trailing : IsUnit p.trailingCoeff)
    (x : K) (live : x≠0) (root : p.eval₂ T.subtype x=0) :
    x∈T ∧ x⁻¹∈T := by
  let : Invertible x:=invertibleOfNonzero live
  have rootInv : p.reverse.eval₂ T.subtype x⁻¹=0 := by
    rw [←invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff T.subtype x p).2 root
  have revLead : IsUnit p.reverse.leadingCoeff := by
    rw [reverse_leadingCoeff]
    exact trailing
  exact ⟨unit_leading_root_mem T p leading x root,
    unit_leading_root_mem T p.reverse revLead x⁻¹ rootInv⟩

variable {R : Type*} [CommRing R]

/-- A degree upper bound and a nonzero residue coefficient
at its endpoint suffice; the original degree need not be
stated as a separate hypothesis. -/
theorem leading_unit_of_section (T : ValuationSubring K) (f : R→+*T)
    (p : R[X]) (d : ℕ) (cap : p.natDegree≤d)
    (read : (p.map ((IsLocalRing.residue T).comp f)).coeff d≠0) :
    IsUnit (p.map f).leadingCoeff := by
  let q:=p.map f
  have lift : IsLocalRing.residue T (q.coeff d)≠0 := by
    simpa only [q,coeff_map,RingHom.comp_apply] using read
  have nz : q.coeff d≠0 := by
    intro h
    exact lift (by rw [h,map_zero])
  have hdeg : q.natDegree=d :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans cap) nz
  change IsUnit q.leadingCoeff
  rw [←coeff_natDegree,hdeg]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp lift

/-- The exact lower coefficient support and its nonzero
reduction pay the trailing unit, without dividing by X^e. -/
theorem trailing_unit_of_section (T : ValuationSubring K) (f : R→+*T)
    (p : R[X]) (e : ℕ) (floor : ∀ n<e,p.coeff n=0)
    (read : (p.map ((IsLocalRing.residue T).comp f)).coeff e≠0) :
    IsUnit (p.map f).trailingCoeff := by
  let q:=p.map f
  have lift : IsLocalRing.residue T (q.coeff e)≠0 := by
    simpa only [q,coeff_map,RingHom.comp_apply] using read
  have nz : q.coeff e≠0 := by
    intro h
    exact lift (by rw [h,map_zero])
  have qnz : q≠0 := by
    intro h
    exact nz (by rw [h,coeff_zero])
  have lo : e≤q.natTrailingDegree := by
    apply le_natTrailingDegree qnz
    intro n hn
    change (p.map f).coeff n=0
    rw [coeff_map,floor n hn,map_zero]
  have hi : q.natTrailingDegree≤e := natTrailingDegree_le_of_ne_zero nz
  have eq : q.natTrailingDegree=e := le_antisymm hi lo
  change IsUnit q.trailingCoeff
  rw [trailingCoeff,eq]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp lift

/-- The source caps and both nonzero reductions give actual
valuative integrality, even when the original polynomial
is not monic and no strict quotient has been expanded. -/
theorem unit_ends_of_section_root (T : ValuationSubring K) (f : R→+*T)
    (p : R[X]) (d e : ℕ) (cap : p.natDegree≤d) (floor : ∀n<e,p.coeff n=0)
    (lead : (p.map ((IsLocalRing.residue T).comp f)).coeff d≠0)
    (trail : (p.map ((IsLocalRing.residue T).comp f)).coeff e≠0)
    (x : K) (live : x≠0) (root : p.eval₂ (T.subtype.comp f) x=0) :
    x∈T ∧ x⁻¹∈T := by
  have step : (p.map f).eval₂ T.subtype x=0 := by
    rw [eval₂_map]
    exact root
  exact unit_end_root_mem_inv T (p.map f)
    (leading_unit_of_section T f p d cap lead)
    (trailing_unit_of_section T f p e floor trail) x live step

end RKResearch.Certified.ValuationUnitRoots
