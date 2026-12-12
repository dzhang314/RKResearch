module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38OrdinaryWordZero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38RearR2Unit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FiveCandidate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The six ordinary words have two exact initial zeros at
the actual oriented center-one lift, once the indicated
formal gate is fitted. No exact numerical word zeros are assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial NormalizedTable
open VerticalCenter1Model (centerOneCubic center_one_cofactor_first_path_Xsq)
open VerticalCenter1Sparse (centerOneCandidateStripE centerOneCandidateStripO)
open VerticalCenter2Model (rawGate)
open VerticalCenter2Coefficients (prime_int_zero)

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]

theorem i38_center_one_gate_forces_words_Xsq (f : PointField→+*IsLocalRing.ResidueField R)
    (a u : R) (G V : R[X]) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0)
    (g₀ : G.coeff 0=a) (v₀ : V.coeff 0=1) (tangent : G.coeff 1=a^2*V.coeff 1)
    (gate : (X:R[X])^5∣rawGate G (C u) V) :
    let p:=historicalSixPairs G (C u) V (i38StrippedQPath G (C u) V)
    (∀i,(X:R[X])^2∣historicalOrdinaryE G V p i) ∧
    (∀i,(X:R[X])^2∣historicalOrdinaryO G V p i) := by
  have au : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp live
  have gu : IsUnit (G.coeff 0) := by rw [g₀]; exact au
  let K:=IsLocalRing.ResidueField R
  have hp : (1031:K)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have twoK : IsUnit (2:K) := by
    refine isUnit_iff_exists_inv.mpr ⟨516,?_⟩
    linear_combination hp
  have two : IsUnit (2:R) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by simpa only [map_ofNat] using twoK.ne_zero)
  have rUnit : IsUnit ((archiveRawNormalizedR G (C u) V 2).coeff 0) := by
    rw [i38_raw_r2_constant_read G V a u g₀ v₀]
    exact i38_center_one_rear_R2_unit f a u orientation cubic
  obtain ⟨h₀,h₁⟩:=center_one_cofactor_first_path_Xsq u a G V clean cubic g₀ v₀ tangent
  exact i38_gate_forces_ordinary_words_Xsq G (C u) V gu two v₀ rUnit h₀ h₁ gate

theorem i38_five_actual_words_Xsq (f : PointField→+*IsLocalRing.ResidueField R)
    (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0)
    (gate : (X:R[X])^5∣rawGate (centerOneI38FiveDiagonal a u w) (C u)
      (C (1:R)+C ((centerOneI38ScaleRead a u w)^2)*X)) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    (∀i,(X:R[X])^2∣centerOneCandidateStripE u d G i) ∧
    (∀i,(X:R[X])^2∣centerOneCandidateStripO u d G i) := by
  let G:=centerOneI38FiveDiagonal a u w
  let d:=centerOneI38ScaleRead a u w
  let V:=C (1:R)+C (d^2)*X
  have g₀ : G.coeff 0=a := center_one_five_diagonal_constant a u w inverse
  have g₁ : G.coeff 1=a^2*d^2 := center_one_five_diagonal_first a u w inverse clean cubic
  have v₀ : V.coeff 0=1 := by
    simp only [V,coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_zero,mul_zero,add_zero]
  have v₁ : V.coeff 1=d^2 := by
    simp only [V,coeff_add,coeff_C_succ,coeff_C_mul,coeff_X_one,zero_add,mul_one]
  have tan : G.coeff 1=a^2*V.coeff 1 := by rw [v₁]; exact g₁
  exact i38_center_one_gate_forces_words_Xsq f a u G V clean cubic orientation live g₀ v₀ tan gate

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
