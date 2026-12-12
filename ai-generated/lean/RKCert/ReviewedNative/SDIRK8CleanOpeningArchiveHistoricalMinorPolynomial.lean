module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalInternalMinorScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Naturality and exact degree sixteen homogeneity of the
literal historical omitted-third minor in its four q inputs.
No specialization of U, primitive quotient, or row expansion
of the determinant is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (omitThree omit_three_eq ordinaryPair)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem row_E_map (f : R→+*S) (g v : R) (p : Fin 6→Pair R) (i : Fin 3) :
    f (historicalOrdinaryE g v p i)=
      historicalOrdinaryE (f g) (f v) (fun j=>archiveMapPair f (p j)) i := by
  simp only [historical_ordinary_E_read,archive_nodalE_map]

private theorem row_O_map (f : R→+*S) (g v : R) (p : Fin 6→Pair R) (i : Fin 3) :
    f (historicalOrdinaryO g v p i)=
      historicalOrdinaryO (f g) (f v) (fun j=>archiveMapPair f (p j)) i := by
  simp only [historical_ordinary_O_read,archive_nodalO_map]

private theorem historical_row_map (f : R→+*S) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (i j : Fin 3) :
    f (historicalOrdinaryRow g v a ε p i j)=
      historicalOrdinaryRow (f g) (f v) (fun k=>f (a k)) (f ε)
        (fun k=>archiveMapPair f (p k)) i j := by
  fin_cases j <;> simp [historicalOrdinaryRow,ordinaryPair,archiveMapPair,archiveForwardP,
    archivedBE,archivedZE,archiveRearD,archiveRearP,archiveRearT,archiveSignedCoefficients,
    archiveFeed,archiveBeta,map_ofNat,row_E_map,row_O_map]

theorem historical_internal_minor_map (f : R→+*S) (g u v : R) (q : Fin 4→R) :
    f (historicalInternalMinor g u v q)=
      historicalInternalMinor (f g) (f u) (f v) (fun i=>f (q i)) := by
  have a : (fun k=>f (historicalInternalForward u k))=historicalInternalForward (f u) := by
    funext k
    fin_cases k <;> simp [historicalInternalForward,map_ofNat]
  have e : f (historicalInternalEpsilon u)=historicalInternalEpsilon (f u) := by
    simp [historicalInternalEpsilon,map_ofNat]
  have p : (fun k=>archiveMapPair f (historicalSixPairs g u v q k))=
      historicalSixPairs (f g) (f u) (f v) (fun k=>f (q k)) := by
    simp only [historical_six_pairs_read]
    exact funext (archive_deck_map f g u v q)
  simp only [historicalInternalMinor,incidenceDet,map_add,map_sub,map_mul,historical_row_map,a,e,p]

private theorem historical_minor_stock_rows (g u v : R) (q : Fin 4→R) :
    historicalInternalMinor g u v q=
      incidenceDet (fun i=>archiveParameterRow g v (historicalInternalForward u)
        (historicalInternalEpsilon u) (archiveCofactorDeck g u v q)
        (archiveCofactorFifth g u v q) (omitThree i)) := by
  unfold historicalInternalMinor
  congr 1
  funext i
  rw [←historical_six_pairs_read]
  exact historical_ordinary_row_read g v (historicalInternalForward u) (historicalInternalEpsilon u)
    (historicalSixPairs g u v q) (archiveCofactorFifth g u v q) i

/-- Each selected ordinary row is scaled by its stock q-guard
weight, and the sum of the three weights is literally 16. -/
theorem historical_internal_minor_homogeneous (g u v h : R) (q : Fin 4→R) :
    historicalInternalMinor g u v (fun i=>h*q i)=h^16*historicalInternalMinor g u v q := by
  rw [historical_minor_stock_rows,historical_minor_stock_rows,
    archive_cofactor_deck_scale,archive_cofactor_fifth_scale]
  have p : archiveMinorGuardPower (3:Fin 4)=16 := rfl
  simpa only [omit_three_eq,p] using archive_parameter_guard_minor g v h
    (historicalInternalForward u) (historicalInternalEpsilon u)
    (archiveCofactorDeck g u v q) (archiveCofactorFifth g u v q) (3:Fin 4)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
