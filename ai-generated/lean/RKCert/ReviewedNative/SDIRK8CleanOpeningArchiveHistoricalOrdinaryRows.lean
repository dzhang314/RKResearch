module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalWordDual
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalClockSlots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The historical ordinary E/O and incidence rows. A left-fold
read of the clock marks agrees with the stock signed word. The
strict hop stays at the end of O; only marks commute in E. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Suffix (omitThree firstMark secondMark archive_word_shared_suffix suffixWord ordinaryPair)

variable {R : Type*} [CommRing R]

def historicalOrdinaryMarks (p : Fin 6→Pair R) (i : Fin 3) : List (Pair R) :=
  [p (firstMark i),p (secondMark i),p 3,p 4]

private theorem historical_archive_word (p : Fin 6→Pair R) (i : Fin 3) :
    archivePairWord p (omitThree i)=(historicalOrdinaryMarks p i).map some := by
  simpa only [historicalOrdinaryMarks,List.map_cons,List.map_nil,suffixWord] using
    archive_word_shared_suffix p i

private theorem signed_mark_move_end (g v : R) (p : Pair R) (w : List (Pair R)) (j : ℕ) :
    signedArchiveFlow g v (some p::w.map some) j=
      signedArchiveFlow g v (w.map some++[some p]) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons q w ih=>
    simp only [List.map_cons,List.cons_append]
    have swap : signedArchiveFlow g v (some p::some q::w.map some) j=
        signedArchiveFlow g v (some q::some p::w.map some) j := by
      simp only [Moment.signed_prefix_mark]
      ring
    rw [swap]
    simp only [Moment.signed_prefix_mark g v q,ih (j+1),ih j]

noncomputable def historicalOrdinaryE (g v : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  g*(ordinaryPair p i).z*
    historicalMomentEval (moment (rearHead g v))
      (historicalFrontWord g ((historicalOrdinaryMarks p i).map some++[some (p 5)]))

noncomputable def historicalOrdinaryO (g v : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  (x.x*(p 5).z-x.z*(p 5).x)*
    historicalMomentEval (moment (rearHead g v))
      (historicalFrontWord g ((historicalOrdinaryMarks p i).map some++[none]))

theorem historical_ordinary_E_read (g v : R) (p : Fin 6→Pair R) (i : Fin 3) :
    historicalOrdinaryE g v p i=archiveParameterE g v p (omitThree i) := by
  have sz : ((historicalOrdinaryMarks p i).map some++[some (p 5)]).length≤5 := by
    simp [historicalOrdinaryMarks]
  simp only [historicalOrdinaryE,archiveParameterE,ordinaryPair,historical_archive_word,
    historical_front_word_read g v _ sz,signed_mark_move_end]

theorem historical_ordinary_O_read (g v : R) (p : Fin 6→Pair R) (i : Fin 3) :
    historicalOrdinaryO g v p i=archiveParameterO g v p (omitThree i) := by
  have sz : ((historicalOrdinaryMarks p i).map some++[none]).length≤5 := by
    simp [historicalOrdinaryMarks]
  simp only [historicalOrdinaryO,archiveParameterO,ordinaryPair,historical_archive_word,
    historical_front_word_read g v _ sz]

noncomputable def historicalOrdinaryRow (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (i : Fin 3) : Fin 3→R :=
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let E:=historicalOrdinaryE g v p i
  let O:=historicalOrdinaryO g v p i
  let B:=archivedBE v q y E O
  let Z:=archivedZE v q y E O
  ![archiveForwardP a x.x q*B,ε*q*Z,ε*y*Z]

theorem historical_ordinary_row_read (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 3) :
    historicalOrdinaryRow g v a ε p i=archiveParameterRow g v a ε p rho (omitThree i) := by
  have ne : omitThree i≠3 := by fin_cases i <;> decide
  simp only [historicalOrdinaryRow,archiveParameterRow,historical_ordinary_E_read,
    historical_ordinary_O_read,ordinaryPair,if_neg ne]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
