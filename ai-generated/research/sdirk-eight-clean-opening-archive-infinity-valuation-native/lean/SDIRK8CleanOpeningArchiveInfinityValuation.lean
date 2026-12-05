module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityTop
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveOppositeValuation

@[expose] public section

/-! On a nonintegral diagonal, its reciprocal lies in the maximal
ideal. The reciprocal-normalized actual clock polynomial alone has
unit leading coefficient, hence also makes the opposite opening
integral. This eliminates the diagonal-membership premise from the
opposite-opening conclusion, without claiming diagonal integrality. -/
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

section Physical

variable [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Retain a named small reciprocal at an actual nonintegral
diagonal. The physical opposite opening is still integral. -/
theorem actual_archive_opposite_mem_of_diagonal_not_mem
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (u : T) (opening : (u:K)=F.t/g)
    (orientation : IsLocalRing.residue T u=559)
    (diagonal_not_mem : g∉T) :
    ∃ x : T, (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 ∧ F.u/g∈T := by
  obtain ⟨x,recip,small⟩:=inverse_small_of_not_mem T g diagonal_not_mem
  have inv : T.subtype x*g=1 := by
    change (x:K)*g=1
    rw [recip,inv_mul_cancel₀ ng]
  have guard:=(actual_archive_parameter_minors F o lo ng hd clean sourceOnly opposite).1
  have sr:=actual_archive_tensor_zero F o lo ng hd guard
  have root : (archiveInfinityS x u).eval₂ T.subtype (F.u/g)=0 := by
    rw [archive_infinity_S_eval₂ T.subtype x u g (F.u/g) inv]
    change (x:K)^42*tensorValue g ((u:K)+F.u/g) ((u:K)*(F.u/g)) SymmetricSource.coefficients=0
    rw [opening,sr,mul_zero]
  exact ⟨x,recip,small,infinity_opposite_root_mem T j x u small orientation (F.u/g) root⟩

/-- Every original common root's opposite opening is integral at
the chosen first-opening place, regardless of the diagonal's
valuation. This is not exclusion of a nonintegral diagonal. -/
theorem actual_archive_opposite_mem
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (u : T) (opening : (u:K)=F.t/g)
    (orientation : IsLocalRing.residue T u=559) :
    F.u/g∈T := by
  by_cases h : g∈T
  · exact actual_archive_opposite_mem_of_diagonal_mem F o lo ng hd clean sourceOnly opposite
      T j u opening orientation h
  · obtain ⟨_,_,_,mem⟩:=actual_archive_opposite_mem_of_diagonal_not_mem F o lo ng hd clean
      sourceOnly opposite T j u opening orientation h
    exact mem

end Physical

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
