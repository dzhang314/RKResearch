module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MonicContradictionCore
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FourthWordHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38WordHeadFactor
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMinorPolynomial
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The actual monic-path head is read from the six explicit
deck pairs and the constant front q slots. Naturality is in
the user's chosen ring map; no mod-cubic arithmetic is here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut NormalizedTable
open VerticalCenter1Model (centerOneCubic center_one_cofactor_first_path_Xsq)
open VerticalCenter2Coefficients (prime_int_zero)

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def i38MonicStrippedQ (a u : R) : Fin 4→R[X] :=
  i38StrippedQPath (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u)

noncomputable def i38MonicStrippedDeck (a u : R) : Fin 6→Pair R[X] :=
  historicalSixPairs (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u) (i38MonicStrippedQ a u)

noncomputable def i38MonicHeadDeck (a u : R) : Fin 6→Pair R :=
  i38FourthHeadDeck (i38MonicStrippedDeck a u)

theorem i38_center_one_word_head_factor_map (f : R→+*S) (g u q₀ q₁ : R) (E O : Fin 3→R) :
    f (i38CenterOneWordHeadFactor g u q₀ q₁ E O)=
      i38CenterOneWordHeadFactor (f g) (f u) (f q₀) (f q₁) (fun j=>f (E j)) (fun j=>f (O j)) := by
  let q : Fin 4→R:=![q₀,q₁,0,0]
  have e:=historical_internal_word_head_map f g u (1:R) q E O
  rw [map_one,i38_center_one_word_head_factor,i38_center_one_word_head_factor] at e
  exact e

variable [IsDomain R] [CharZero R]

theorem i38_monic_literal_head_map_read (f : R→+*S) (a u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (hx : (X:R[X])^2∣(i38MonicStrippedDeck a u 4).x)
    (hz : (X:R[X])^2∣(i38MonicStrippedDeck a u 4).z) :
    let d:=fun i=>archiveMapPair f (i38MonicHeadDeck a u i)
    f (i38MonicLiteralHead a u)=
      i38CenterOneWordHeadFactor (f a) (f u) (f ((i38MonicStrippedQ a u 0).eval 0))
        (f ((i38MonicStrippedQ a u 1).eval 0))
        (fun i=>historicalOrdinaryE (f a) (1:S) d i) (fun i=>historicalOrdinaryO (f a) (1:S) d i) := by
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  let Q:=i38MonicStrippedQ a u
  let P:=i38MonicStrippedDeck a u
  let d:=fun i=>archiveMapPair f (i38MonicHeadDeck a u i)
  have init:=i38_monic_path_initials a u 4 (by decide) clean root
  have g₀ : G.eval 0=a := (coeff_zero_eq_eval_zero G).symm.trans init.1
  have v₀ : V.eval 0=1 := (coeff_zero_eq_eval_zero V).symm.trans init.2.2.1
  have u₀ : (C u).eval 0=u := eval_C
  have e (i : Fin 3) : f ((historicalOrdinaryE G V P i).coeff 2)=historicalOrdinaryE (f a) (1:S) d i := by
    rw [(i38_fourth_word_head_read G V P i hx hz).1,row_E_map,g₀,v₀,map_one] <;> rfl
  have o (i : Fin 3) : f ((historicalOrdinaryO G V P i).coeff 2)=historicalOrdinaryO (f a) (1:S) d i := by
    rw [(i38_fourth_word_head_read G V P i hx hz).2,row_O_map,g₀,v₀,map_one] <;> rfl
  change f (historicalInternalWordHead (G.eval 0) ((C u).eval 0) (V.eval 0) (fun i=>(Q i).eval 0)
    (fun i=>(historicalOrdinaryE G V P i).coeff 2) (fun i=>(historicalOrdinaryO G V P i).coeff 2))=_
  rw [historical_internal_word_head_map,g₀,u₀,v₀,map_one,i38_center_one_word_head_factor,funext e,funext o]

theorem i38_monic_fourth_slot_Xsq [IsLocalRing R] (f : PointField→+*IsLocalRing.ResidueField R)
    (a u : R) (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (orientation : IsLocalRing.residue R u=559) (live : IsLocalRing.residue R a≠0) :
    (X:R[X])^2∣(i38MonicStrippedDeck a u 4).x ∧ (X:R[X])^2∣(i38MonicStrippedDeck a u 4).z := by
  let G:=i38MonicDiagonal a u 4
  let V:=i38MonicRear a u
  have init:=i38_monic_path_initials a u 4 (by decide) clean root
  have v₀ : V.coeff 0=1 := init.2.2.1
  have g₀ : G.coeff 0=a := init.1
  have tangent : G.coeff 1=a^2*V.coeff 1 := by
    change (i38MonicDiagonal a u 4).coeff 1=a^2*(i38MonicRear a u).coeff 1
    rw [init.2.2.2]
    exact init.2.1
  obtain ⟨z₀,z₁⟩:=center_one_cofactor_first_path_Xsq u a G V clean root g₀ v₀ tangent
  have Gunit : IsUnit (G.coeff 0) := by
    rw [g₀]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp live
  let K:=IsLocalRing.ResidueField R
  have hp : (1031:K)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have twoK : IsUnit (2:K) := by
    refine isUnit_iff_exists_inv.mpr ⟨516,?_⟩
    linear_combination hp
  have two : IsUnit (2:R) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by simpa only [map_ofNat] using twoK.ne_zero)
  have rUnit : IsUnit ((archiveRawNormalizedR G (C u) V 2).coeff 0) := by
    rw [i38_raw_r2_constant_read G V a u g₀ v₀]
    exact i38_center_one_rear_R2_unit f a u orientation root
  exact i38_stripped_fourth_middle_Xsq G (C u) V Gunit two v₀ rUnit z₀ z₁
    (i38_monic_gate_five a u clean root)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
