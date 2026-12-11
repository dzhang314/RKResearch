module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenterRow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The explicit center-factor row specializes by ring homomorphisms
and equals the actual monic vertical quotient times the two remaining
center factors. Cancellation is by a monic polynomial, so no domain or
unit assumption is made on a computational coefficient quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

theorem vertical_rest_map (f : R→+*S) (c : Fin 3) (v : R) :
    f (verticalRest c v)=verticalRest c (f v) := by
  fin_cases c <;> simp [verticalRest,map_ofNat]

private theorem center_word_map (f : R→+*S) (g v : R)
    (w : List (Option (Pair R))) (j : ℕ) :
    f (signedArchiveFlow g v w j)=signedArchiveFlow (f g) (f v) (w.map (mapOp f)) j := by
  simp [signedArchiveFlow,flow_map,List.map_append,mapOp,map_ofNat]

private theorem center_pair_word_map (f : R→+*S) (p : Fin 6→Pair R) (i : Fin 4) :
    (archivePairWord p i).map (mapOp f)=archivePairWord (fun k=>archiveMapPair f (p k)) i := by
  simp [archivePairWord,List.map_map,Function.comp_def,mapOp,archiveMapPair]

private theorem center_terminal_map (f : R→+*S) (g : R)
    (w : List (Option (Pair R))) (h : ℕ→R) (j : ℕ) :
    f (readTerminal g w h j)=readTerminal (f g) (w.map (mapOp f)) (fun n=>f (h n)) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons o w ih=>
    cases o with
    | none=>simp only [readTerminal,List.map_cons,mapOp,map_sub,map_mul,ih]
    | some p=>
      cases p
      simp only [readTerminal,List.map_cons,mapOp,map_sub,map_mul,map_natCast,ih]

private theorem vertical_shift_map (f : R→+*S) (c : Fin 3) (g v : R) :
    (fun j=>f (verticalShiftQuot g v c j))=verticalShiftQuot (f g) (f v) c := by
  funext j
  fin_cases c <;> fin_cases j <;> simp [verticalShiftQuot,map_ofNat]

private theorem center_moment_map (f : R→+*S) (p : Fin 4→R) (j : ℕ) :
    f (moment p j)=moment (fun k=>f (p k)) j := by
  simp [moment,dotFour,basisMoment]

private theorem center_shift_moment_map (f : R→+*S) (c : Fin 3) (g v : R) :
    (fun j=>f (moment (verticalShiftQuot g v c) j))=
      moment (verticalShiftQuot (f g) (f v) c) := by
  funext j
  rw [center_moment_map,vertical_shift_map]

def CenterNodal.map (f : R→+*S) (A : CenterNodal R) : CenterNodal S :=
  ⟨f A.main,f A.eCorrection,f A.oCorrection⟩

theorem archive_center_nodal_map (f : R→+*S) (c : Fin 3) (g v : R)
    (p : Fin 6→Pair R) (d : R) (i : Fin 4) :
    (archiveCenterNodal c g v p d i).map f=
      archiveCenterNodal c (f g) (f v) (fun k=>archiveMapPair f (p k)) (f d) i := by
  simp only [CenterNodal.map,archiveCenterNodal,map_mul,map_neg,map_sub,center_word_map,
    List.map_append,List.map_cons,List.map_nil,mapOp,center_pair_word_map,archiveMapPair,
    center_terminal_map,center_shift_moment_map]

private theorem center_be_quot_map (f : R→+*S) (c : Fin 3) (v q y : R) :
    f (verticalBEQuot c v q y)=verticalBEQuot c (f v) (f q) (f y) := by
  fin_cases c <;> simp [verticalBEQuot,map_ofNat]

private theorem center_ze_quot_map (f : R→+*S) (c : Fin 3) (v q y : R) :
    f (verticalZEQuot c v q y)=verticalZEQuot c (f v) (f q) (f y) := by
  fin_cases c <;> simp [verticalZEQuot,map_ofNat]

private theorem center_be_map (f : R→+*S) (c : Fin 3) (v q y : R) (B : CenterNodal R) :
    f (archiveCenterBE c v q y B)=archiveCenterBE c (f v) (f q) (f y) (B.map f) := by
  simp [archiveCenterBE,CenterNodal.map,center_be_quot_map,archiveDividedBE,
    archiveBeta,archiveFeed,archiveRearD,archiveSignedCoefficients,map_ofNat]

private theorem center_ze_map (f : R→+*S) (c : Fin 3) (v q y : R) (B : CenterNodal R) :
    f (archiveCenterZE c v q y B)=archiveCenterZE c (f v) (f q) (f y) (B.map f) := by
  simp [archiveCenterZE,CenterNodal.map,center_ze_quot_map,archiveDividedZE,
    archiveRearT,archiveRearPWithoutBeta,archiveSignedCoefficients,archiveFeed,archiveBeta,map_ofNat]

theorem archive_divided_center_row_map (f : R→+*S) (c : Fin 3) (g v : R)
    (a : Fin 3→R) (ε : R) (p : Fin 6→Pair R) (rho : Pair R) (d : R) (i : Fin 4) (k : Fin 3) :
    f (archiveDividedCenterRow c g v a ε p rho d i k)=
      archiveDividedCenterRow c (f g) (f v) (fun j=>f (a j)) (f ε)
        (fun j=>archiveMapPair f (p j)) (archiveMapPair f rho) (f d) i k := by
  by_cases fourth : i=3
  · fin_cases k <;> simp [archiveDividedCenterRow,fourth,center_be_map,center_ze_map,
      archive_center_nodal_map,archiveMapPair,archiveFifthNumerator,archiveForwardP,archiveForwardT,map_ofNat]
  · fin_cases k <;> simp [archiveDividedCenterRow,fourth,center_be_map,center_ze_map,
      archive_center_nodal_map,archiveMapPair,archiveForwardP,map_ofNat]

theorem archive_raw_center_row_map (f : R→+*S) (c : Fin 3) (g u v : R) (i : Fin 4) (k : Fin 3) :
    f (archiveRawCenterRow c g u v i k)=archiveRawCenterRow c (f g) (f u) (f v) i k := by
  have aeq : (fun j=>f (archiveCleanForwardNumerator u j))=archiveCleanForwardNumerator (f u) := by
    funext j
    fin_cases j <;> simp [archiveCleanForwardNumerator,map_ofNat]
  have peq : (fun j=>archiveMapPair f (archiveRawReducedDeck g u v j))=
      archiveRawReducedDeck (f g) (f u) (f v):=funext (archive_raw_reduced_deck_map f g u v)
  unfold archiveRawCenterRow
  rw [archive_divided_center_row_map,aeq,peq,archive_raw_reduced_rho_map]
  simp [vertical_rest_map,archive_raw_normalized_R_map,map_ofNat]

private theorem center_factor_monic (c : Fin 3) :
    (verticalFactor c (X:R[X])).Monic := by
  fin_cases c
  · exact monic_X.pow 3
  · simpa [verticalFactor] using (monic_X_sub_C (1:R)).pow 2
  · change ((X:R[X]) - (2:R[X])).Monic
    rw [show (2:R[X]) = C (2:R) from (map_ofNat C 2).symm]
    exact monic_X_sub_C (2:R)

theorem archive_center_row_polynomial (h2 : IsUnit (2:R)) (c : Fin 3) (g u : R)
    (i : Fin 4) (k : Fin 3) :
    archiveRawCenterRow c (C g) (C u) (X:R[X]) i k=
      verticalRest c (X:R[X])*archiveVerticalRowQuotient g u i k := by
  have e : verticalFactor c (X:R[X])*archiveRawCenterRow c (C g) (C u) X i k=
      verticalFactor c (X:R[X])*
        (verticalRest c (X:R[X])*archiveVerticalRowQuotient g u i k) := by
    calc
      _=archiveRawDividedRow (C g) (C u) (X:R[X]) i k:=
        (archive_raw_center_factor c (C g) (C u) (X:R[X]) i k).symm
      _=rearGuard (X:R[X])*archiveVerticalRowQuotient g u i k:=
        archive_raw_vertical_factor h2 g u i k
      _=_:=by rw [rear_guard_center_split c (X:R[X]),mul_assoc]
  have q:=congrArg (fun p : R[X]=>p /ₘ verticalFactor c (X:R[X])) e
  simpa only [mul_divByMonic_cancel_left _ (center_factor_monic (R:=R) c)] using q

theorem archive_center_row_read (h2 : IsUnit (2:R)) (c : Fin 3) (g u v : R)
    (i : Fin 4) (k : Fin 3) :
    archiveRawCenterRow c g u v i k=verticalRest c v*archiveVerticalRow g u v i k := by
  let f:=evalRingHom v
  have e:=congrArg f (archive_center_row_polynomial h2 c g u i k)
  rw [archive_raw_center_row_map,map_mul,vertical_rest_map] at e
  simpa only [f,coe_evalRingHom,eval_C,eval_X,archiveVerticalRow] using e

def archiveCenterMinor (c : Fin 3) (g u v : R) (pick : Fin 3→Fin 4) : R :=
  incidenceDet (fun j=>archiveRawCenterRow c g u v (pick j))

theorem archive_center_minor_map (f : R→+*S) (c : Fin 3) (g u v : R) (pick : Fin 3→Fin 4) :
    f (archiveCenterMinor c g u v pick)=archiveCenterMinor c (f g) (f u) (f v) pick := by
  simp [archiveCenterMinor,incidenceDet,archive_raw_center_row_map]

theorem archive_center_minor_read (h2 : IsUnit (2:R)) (c : Fin 3) (g u v : R)
    (pick : Fin 3→Fin 4) :
    archiveCenterMinor c g u v pick=(verticalRest c v)^3*archiveVerticalMinor g u v pick := by
  unfold archiveCenterMinor archiveVerticalMinor
  have h : (fun j : Fin 3 => archiveRawCenterRow c g u v (pick j)) =
      (fun j k => verticalRest c v * archiveVerticalRow g u v (pick j) k) := by
    funext j k
    exact archive_center_row_read h2 c g u v (pick j) k
  rw [h]
  rw [incidenceDet_row_scale]
  ring

end Ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
