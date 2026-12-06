module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityTop
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningActualTensorZero
public import RKCert.ReviewedNative.ValuationUnitRootIngress

@[expose] public section

/-! Only the nonintegral-diagonal branch. The original clean
clock zero now supplies the physical normalized root directly,
with no archive incidence or global projection prerequisite. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open RKResearch.Certified.ValuationUnitRoots

variable {K : Type*} [Field K]

theorem inverse_small_of_not_mem (T : ValuationSubring K) (g : K) (h : g∉T) :
    ∃ x : T, (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 := by
  have small : g⁻¹∈T.nonunits := T.inv_mem_nonunits_iff.mpr (Or.inr h)
  obtain ⟨mem,vanish⟩ :=
    (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A:=T)).mp small
  exact ⟨⟨g⁻¹,mem⟩,rfl,(IsLocalRing.residue_eq_zero_iff _).2 vanish⟩

/-- A root of the normalized reciprocal clock is integral at
reciprocal zero and the selected residue orientation. -/
theorem infinity_opposite_root_mem (T : ValuationSubring K)
    (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (x u : T) (small : IsLocalRing.residue T x=0)
    (orientation : IsLocalRing.residue T u=559)
    (v : K) (root : (archiveInfinityS x u).eval₂ T.subtype v=0) :
    v∈T := by
  have read : ((archiveInfinityS x u).map (IsLocalRing.residue T)).coeff 18≠0 := by
    rw [archive_infinity_S_map,small,orientation]
    exact archive_infinity_top_nonzero j
  have unit := leading_unit_of_section T (RingHom.id T) (archiveInfinityS x u) 18
    (archive_infinity_S_top x u).1 (by simpa only [RingHom.comp_id] using read)
  rw [Polynomial.map_id] at unit
  exact unit_leading_root_mem T _ unit v root

theorem infinity_integral_root_centers (T : ValuationSubring K)
    (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (x u v : T) (small : IsLocalRing.residue T x=0)
    (orientation : IsLocalRing.residue T u=559)
    (root : (archiveInfinityS x u).eval v=0) :
    IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
      2*IsLocalRing.residue T v=1 := by
  let ρ:=IsLocalRing.residue T
  have reduce : (archiveInfinityS (0:IsLocalRing.ResidueField T) 559).eval (ρ v)=0 := by
    have z:=congrArg ρ root
    rw [←eval_map_apply,archive_infinity_S_map,small,orientation,map_zero] at z
    exact z
  exact archive_infinity_residue_center j (ρ v) reduce

/-- The first-opening algebraic relation holds in the actual
valuation subring, not merely after reduction. -/
theorem first_opening_quadratic_lift (T : ValuationSubring K) (u : T)
    (clean : beta (u:K)=0) : u^2=1+2*u := by
  change 1+2*(u:K)-(u:K)^2=0 at clean
  have eq : (u:K)^2=1+2*(u:K) := (sub_eq_zero.mp clean).symm
  have inj : Function.Injective T.subtype := fun a b h=>Subtype.ext h
  apply inj
  simpa only [map_pow,map_add,map_one,map_mul,map_ofNat,ValuationSubring.coe_subtype] using eq

variable [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- On the actual clean chart, a nonintegral diagonal has a small
reciprocal and the original opposite opening is integral. The
normalized clock alone pays the three residue alternatives; no
source-only defect, opposite beta, or incidence assumption is used. -/
theorem actual_clean_archive_infinity_centers
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0)
    (T : ValuationSubring K) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (u : T) (opening : (u:K)=F.t/g)
    (orientation : IsLocalRing.residue T u=559)
    (diagonal_not_mem : g∉T) :
    u^2=1+2*u ∧
    ∃ x v : T, (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 ∧
      (v:K)=F.u/g ∧ (archiveInfinityS x u).eval v=0 ∧
      (IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
        2*IsLocalRing.residue T v=1) := by
  have uclean : beta (u:K)=0 := by rw [opening]; exact clean
  refine ⟨first_opening_quadratic_lift T u uclean,?_⟩
  obtain ⟨x,recip,small⟩:=inverse_small_of_not_mem T g diagonal_not_mem
  have inv : T.subtype x*g=1 := by
    change (x:K)*g=1
    rw [recip,inv_mul_cancel₀ ng]
  have sr:=actual_clean_archive_tensor_zero F o lo ng hd clean
  have rootK : (archiveInfinityS x u).eval₂ T.subtype (F.u/g)=0 := by
    rw [archive_infinity_S_eval₂ T.subtype x u g (F.u/g) inv]
    change (x:K)^42*tensorValue g ((u:K)+F.u/g) ((u:K)*(F.u/g)) SymmetricSource.coefficients=0
    rw [opening,sr,mul_zero]
  have mem:=infinity_opposite_root_mem T j x u small orientation (F.u/g) rootK
  let v : T:=⟨F.u/g,mem⟩
  have rootT : (archiveInfinityS x u).eval v=0 := by
    have inj : Function.Injective T.subtype := fun a b h=>Subtype.ext h
    apply inj
    rw [map_zero T.subtype,←eval₂_at_apply]
    exact rootK
  exact ⟨x,v,recip,small,rfl,rootT,
    infinity_integral_root_centers T j x u v small orientation rootT⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
