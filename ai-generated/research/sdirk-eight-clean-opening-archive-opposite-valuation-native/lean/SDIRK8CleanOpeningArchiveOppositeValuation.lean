module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingLHTransfer
public import RKCert.ReviewedNative.ValuationUnitRootIngress

@[expose] public section

/-! If the diagonal belongs to the selected valuation ring, the actual
opposite opening belongs to it as well. The diagonal's membership is
an explicit hypothesis, not a conclusion of the leading-pair lemma. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open RKResearch.Certified.ValuationUnitRoots

variable {K : Type*} [Field K]

private theorem root_mem_at_cap (T : ValuationSubring K)
    (p : T[X]) (d : ℕ) (cap : p.natDegree≤d)
    (read : (p.map (IsLocalRing.residue T)).coeff d≠0)
    (v : K) (root : p.eval₂ T.subtype v=0) : v∈T := by
  have unit := leading_unit_of_section T (RingHom.id T) p d cap
    (by simpa only [RingHom.comp_id] using read)
  rw [Polynomial.map_id] at unit
  exact unit_leading_root_mem T p unit v root

/-- Both polynomials are integral because the two parameters are
elements of T. At least one actual highest allowed coefficient is
a residue unit, so their common root is also integral. This statement
does not require the diagonal to be a unit in T. -/
theorem opposite_root_mem_of_leading_pair (T : ValuationSubring K)
    (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (γ u : T) (orientation : IsLocalRing.residue T u=559)
    (v : K)
    (sroot : (archiveOppositeS γ u).eval₂ T.subtype v=0)
    (iroot : (archiveRawOppositeI3 γ u).eval₂ T.subtype v=0) :
    v∈T := by
  let ρ:=IsLocalRing.residue T
  let p:=archiveOppositeS γ u
  let q:=archiveRawOppositeI3 γ u
  have ps : p.map ρ=archiveOppositeS (ρ γ) (559:IsLocalRing.ResidueField T) := by
    change (archiveOppositeS γ u).map ρ=_
    rw [archive_opposite_S_map,orientation]
  have qs : q.map ρ=archiveRawOppositeI3 (ρ γ) (559:IsLocalRing.ResidueField T) := by
    change (archiveRawOppositeI3 γ u).map ρ=_
    rw [archive_raw_opposite_I3_map,orientation]
  have no_pair:=actual_leading_lh_no_common_root j (ρ γ)
  by_cases hs : (p.map ρ).coeff 18=0
  · have hi : (q.map ρ).coeff 348≠0 := by
      intro hi
      exact no_pair ⟨by simpa only [ps] using hs,by simpa only [qs] using hi⟩
    exact root_mem_at_cap T q 348 (archive_raw_opposite_I3_top γ u).1 hi v iroot
  · exact root_mem_at_cap T p 18 (archive_opposite_S_top γ u).1 hs v sroot

section Physical

variable [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Original clean-source tableau, at the oriented first-opening
place. Use exactly the original actual tensor and raw omitted-minor
zeros; no normalized cofactor is divided by in the residue field. -/
theorem actual_archive_opposite_mem_of_diagonal_mem
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (u : T) (opening : (u:K)=F.t/g)
    (orientation : IsLocalRing.residue T u=559)
    (diagonal_mem : g∈T) :
    F.u/g∈T := by
  let γ : T:=⟨g,diagonal_mem⟩
  let e : T[X]→+*K:=eval₂RingHom T.subtype (F.u/g)
  have eg : e (C γ)=g := by
    change (C γ).eval₂ T.subtype (F.u/g)=g
    rw [eval₂_C]; rfl
  have eu : e (C u)=F.t/g := by
    change (C u).eval₂ T.subtype (F.u/g)=F.t/g
    rw [eval₂_C]
    exact opening
  have ev : e (X:T[X])=F.u/g := by
    change (X:T[X]).eval₂ T.subtype (F.u/g)=F.u/g
    exact eval₂_X _ _
  have guard:=(actual_archive_parameter_minors F o lo ng hd clean sourceOnly opposite).1
  have sr : (archiveOppositeS γ u).eval₂ T.subtype (F.u/g)=0 := by
    change e (tensorValue (C γ) (C u+X) (C u*X) SymmetricSource.coefficients)=0
    rw [FrontClock.map_tensor,map_add,map_mul,eg,eu,ev]
    exact actual_archive_tensor_zero F o lo ng hd guard
  have ir : (archiveRawOppositeI3 γ u).eval₂ T.subtype (F.u/g)=0 := by
    change e (archiveRawI3 (C γ) (C u) (X:T[X]))=0
    rw [archive_raw_I3_map,eg,eu,ev,←archive_clean_polynomial_minor_last_eq_rawI3]
    exact actual_archive_clean_polynomial_minors F o lo ng hd clean sourceOnly opposite 3
  exact opposite_root_mem_of_leading_pair T j γ u orientation (F.u/g) sr ir

end Physical

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
