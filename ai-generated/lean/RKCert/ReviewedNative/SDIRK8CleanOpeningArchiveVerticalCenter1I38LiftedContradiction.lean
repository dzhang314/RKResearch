module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FiveCandidate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38Candidate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ScaleUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawInternalWeighted
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentTruncatedObstruction

@[expose] public section

/-! The conditional last lifted step. The exact physical
product zero already implies the raw historical minor is zero.
The named witness scale is inverted in the same local ring;
it is not identified with the actual gate derivative. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial Moment.PrincipalPower
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter2Model (rawGate rawGatePoly)
open VerticalHistorical (centerOneI38ScaleRead centerOneI38FiveDiagonal
  center_one_i38_scale_nonzero_residue center_one_five_diagonal_constant center_one_five_diagonal_first)

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]

theorem center_one_fixed_candidate_puncture_contradiction (g u v a w h : R)
    (inverse : w*(1470:R)=1) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:IsLocalRing.ResidueField R)=0) (orient : IsLocalRing.residue R u=559)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (puncture : v-1≠0) (small : IsLocalRing.residue R (v-1)=0)
    (actual : rawGate g u v=0)
    (liveDeriv : IsUnit ((rawGatePoly u (1:R)).derivative.eval a))
    (physicalZero : centerOnePuncturedProduct g u v=0)
    (headLive : IsLocalRing.residue R h≠0)
    (gate : (X:R[X])^5∣rawGate (centerOneI38FiveDiagonal a u w) (C u)
      (C (1:R)+C ((centerOneI38ScaleRead a u w)^2)*X))
    (e : ∀i,(X:R[X])^2∣centerOneCandidateStripE u (centerOneI38ScaleRead a u w)
      (centerOneI38FiveDiagonal a u w) i)
    (o : ∀i,(X:R[X])^2∣centerOneCandidateStripO u (centerOneI38ScaleRead a u w)
      (centerOneI38FiveDiagonal a u w) i)
    (head : (X:R[X])^7∣centerOneStrippedMinorPath u (centerOneI38ScaleRead a u w)
      (centerOneI38FiveDiagonal a u w)-C h*X^6) : False := by
  let ρ:=IsLocalRing.residue R
  let G:=centerOneI38FiveDiagonal a u w
  let d:=centerOneI38ScaleRead a u w
  have unit : IsUnit d := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (center_one_i38_scale_nonzero_residue a u w cubic inverse hp orient)
  obtain ⟨s,inv⟩:=isUnit_iff_exists_inv'.mp unit
  let τ:=s^2*(v-1)
  have ns : s≠0 := (isUnit_iff_exists_inv.mpr ⟨d,inv⟩ : IsUnit s).ne_zero
  have nt : τ≠0 := mul_ne_zero (pow_ne_zero 2 ns) puncture
  have st : ρ τ=0 := by
    change (IsLocalRing.residue R) (s^2*(v-1))=0
    rw [map_mul,small,mul_zero]
  have near := center_one_scaled_candidate_five_raw_head g u v a d s h G clean cubic
    same small actual liveDeriv inv
    (center_one_five_diagonal_constant a u w inverse)
    (center_one_five_diagonal_first a u w inverse clean cubic) gate e o head
  have rawZero : centerOneRawInternal g u v=0 := by
    rw [center_one_raw_internal_scale g u v clean,physicalZero,mul_zero]
  rw [rawZero] at near
  exact Moment.leading_near_impossible ρ τ h 38 nt st headLive (near_symm near)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
