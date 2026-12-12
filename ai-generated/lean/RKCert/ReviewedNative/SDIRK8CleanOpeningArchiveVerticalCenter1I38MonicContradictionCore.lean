module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MonicGate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ActualWordsStructural
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalWordTwoHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38LiftedContradiction

@[expose] public section

/-! The D-based lifted obstruction now needs only the nonzero
residue of its actual scalar head. No archived jet comparison
or numerical scalar assumption is hidden in the head definition. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial NormalizedTable
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse
open VerticalCenter2Model (rawGate)
open Moment.PrincipalPower

variable {R : Type*} [CommRing R]

noncomputable def i38MonicLiteralHead (a u : R) : R :=
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  let Q:=i38StrippedQPath G (C u) V
  let P:=historicalSixPairs G (C u) V Q
  historicalInternalWordHead (G.eval 0) ((C u).eval 0) (V.eval 0) (fun i=>(Q i).eval 0)
    (fun i=>(historicalOrdinaryE G V P i).coeff 2)
    (fun i=>(historicalOrdinaryO G V P i).coeff 2)

variable [IsDomain R] [CharZero R] [IsLocalRing R]

theorem i38_monic_actual_words_Xsq (f : PointField→+*IsLocalRing.ResidueField R)
    (a u : R) (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0) :
    let G:=i38MonicDiagonal a u 4
    let D:=i38MonicScale a u
    (∀i,(X:R[X])^2∣centerOneCandidateStripE u D G i) ∧
    (∀i,(X:R[X])^2∣centerOneCandidateStripO u D G i) := by
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  have init:=i38_monic_path_initials a u 4 (by decide) clean root
  have tangent : G.coeff 1=a^2*V.coeff 1 := by
    change (i38MonicDiagonal a u 4).coeff 1=a^2*(i38MonicRear a u).coeff 1
    rw [init.2.2.2]
    exact init.2.1
  exact i38_center_one_gate_forces_words_Xsq f a u G V clean root orientation live init.1
    init.2.2.1 tangent (i38_monic_gate_five a u clean root)

theorem i38_monic_literal_head_prefix (f : PointField→+*IsLocalRing.ResidueField R)
    (a u : R) (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0) :
    (X:R[X])^7∣centerOneStrippedMinorPath u (i38MonicScale a u) (i38MonicDiagonal a u 4)-
      C (i38MonicLiteralHead a u)*X^6 := by
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  let Q:=i38StrippedQPath G (C u) V
  obtain ⟨E,O⟩:=i38_monic_actual_words_Xsq f a u clean root orientation live
  exact historical_internal_word_two G (C u) V Q E O

theorem i38_monic_lift_puncture_contradiction (f : PointField→+*IsLocalRing.ResidueField R)
    (g u v a : R) (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (small : IsLocalRing.residue R (v-1)=0) (puncture : v-1≠0)
    (gate : rawGate g u v=0) (derivativeLive : IsUnit (i38MonicScale a u))
    (physicalZero : centerOnePuncturedProduct g u v=0)
    (headLive : IsLocalRing.residue R (i38MonicLiteralHead a u)≠0) : False := by
  let D:=i38MonicScale a u
  let G:=i38MonicDiagonal a u 4
  let h:=i38MonicLiteralHead a u
  obtain ⟨w,inv⟩:=isUnit_iff_exists_inv'.mp derivativeLive
  let τ:=w^2*(v-1)
  have nw : w≠0 := (isUnit_iff_exists_inv.mpr ⟨D,inv⟩ : IsUnit w).ne_zero
  have nt : τ≠0 := mul_ne_zero (pow_ne_zero 2 nw) puncture
  have st : IsLocalRing.residue R τ=0 := by
    change (IsLocalRing.residue R) (w^2*(v-1))=0
    rw [map_mul,small,mul_zero]
  obtain ⟨E,O⟩:=i38_monic_actual_words_Xsq f a u clean root orientation live
  have init:=i38_monic_path_initials a u 4 (by decide) clean root
  have near:=center_one_scaled_candidate_five_raw_head g u v a D w h G clean root
    same small gate derivativeLive inv init.1 init.2.1 (i38_monic_gate_five a u clean root)
    E O (i38_monic_literal_head_prefix f a u clean root orientation live)
  have rawZero : centerOneRawInternal g u v=0 := by
    rw [center_one_raw_internal_scale g u v clean,physicalZero,mul_zero]
  rw [rawZero] at near
  exact Moment.leading_near_impossible (IsLocalRing.residue R) τ h 38 nt st headLive (near_symm near)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
