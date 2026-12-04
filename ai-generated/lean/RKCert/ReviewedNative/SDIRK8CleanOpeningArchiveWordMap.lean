module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCofactorScaling
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Coefficient maps on the existing archive word, clock-pair,
and nodal readings. Only the old flow map handles recursion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock IntegralWord GradedPathHeight.MiddlePencil

variable {R S : Type*} [CommRing R] [CommRing S]

def archiveMapPair (f : R→+*S) (p : Pair R) : Pair S := ⟨f p.x,f p.z⟩

private theorem signed_word_map (f : R→+*S) (g v : R)
    (w : List (Option (Pair R))) (j : ℕ) :
    f (signedArchiveFlow g v w j)=signedArchiveFlow (f g) (f v) (w.map (mapOp f)) j := by
  simp [signedArchiveFlow,flow_map,List.map_append,mapOp,map_ofNat]

private theorem balanced_word_map (f : R→+*S) (g u v : R) (w : List (Option (Pair R))) :
    f (balancedArchiveFlow g u v w)=
      balancedArchiveFlow (f g) (f u) (f v) (w.map (mapOp f)) := by
  simp [balancedArchiveFlow,signed_word_map,mapOp,map_ofNat]

private theorem affine_word_map (f : R→+*S) (w : List (Option R)) :
    (w.map affine).map (mapOp f)=(w.map (Option.map f)).map affine := by
  simp only [List.map_map]
  congr 1
  funext z
  cases z <;> simp [affine,mapOp]

private theorem clock_slot_map (f : R→+*S) (i : Fin 3) :
    (archiveClockSlot (R:=R) i).map (Option.map f)=archiveClockSlot (R:=S) i := by
  fin_cases i <;> simp [archiveClockSlot]

private theorem raw_cells_map (f : R→+*S) (g u v : R) (w : List (Option R)) (i j : Fin 3) :
    f (archiveRawCells g u v w i j)=
      archiveRawCells (f g) (f u) (f v) (w.map (Option.map f)) i j := by
  simp only [archiveRawCells,balanced_word_map,affine_word_map,List.map_append,clock_slot_map]

theorem archive_cells_map (f : R→+*S) (g u v : R) (w : List (Option R)) (i j : Fin 3) :
    f (archiveCells g u v w i j)=
      archiveCells (f g) (f u) (f v) (w.map (Option.map f)) i j := by
  by_cases h : i=1 <;> simp [archiveCells,reflected,h,raw_cells_map]

private theorem cofactor_table_map (f : R→+*S) (g u v : R)
    (q : Fin 4→R) (w : List (Option R)) (i j : Bool) :
    f (archiveCofactorTable g u v q w i j)=
      archiveCofactorTable (f g) (f u) (f v) (fun k=>f (q k)) (w.map (Option.map f)) i j := by
  cases i <;> cases j <;> simp [archiveCofactorTable,archivePairedShift,archive_cells_map]

private theorem cofactor_middle_map (f : R→+*S) (g u v : R) (q : Fin 4→R) (front : Bool) :
    archiveMapPair f (archiveCofactorMiddle g u v q front)=
      archiveCofactorMiddle (f g) (f u) (f v) (fun k=>f (q k)) front := by
  cases front <;>
    simp [archiveCofactorMiddle,archiveMapPair,rowCross,colCross,cofactor_table_map]

theorem archive_deck_map (f : R→+*S) (g u v : R) (q : Fin 4→R) (i : Fin 6) :
    archiveMapPair f (archiveCofactorDeck g u v q i)=
      archiveCofactorDeck (f g) (f u) (f v) (fun k=>f (q k)) i := by
  fin_cases i
  · simp [archiveCofactorDeck,archiveMapPair]
  · simp [archiveCofactorDeck,archiveMapPair,map_ofNat]
  · simp [archiveCofactorDeck,archiveMapPair]
  · exact cofactor_middle_map f g u v q true
  · exact cofactor_middle_map f g u v q false
  · simp [archiveCofactorDeck,archiveMapPair]

private theorem pair_word_map (f : R→+*S) (pairs : Fin 6→Pair R) (i : Fin 4) :
    (archivePairWord pairs i).map (mapOp f)=archivePairWord (fun k=>archiveMapPair f (pairs k)) i := by
  simp [archivePairWord,List.map_map,Function.comp_def,mapOp,archiveMapPair]

theorem archive_nodalE_map (f : R→+*S) (g v : R) (pairs : Fin 6→Pair R) (i : Fin 4) :
    f (archiveParameterE g v pairs i)=
      archiveParameterE (f g) (f v) (fun k=>archiveMapPair f (pairs k)) i := by
  simp [archiveParameterE,signed_word_map,pair_word_map,mapOp,archiveMapPair]

theorem archive_nodalO_map (f : R→+*S) (g v : R) (pairs : Fin 6→Pair R) (i : Fin 4) :
    f (archiveParameterO g v pairs i)=
      archiveParameterO (f g) (f v) (fun k=>archiveMapPair f (pairs k)) i := by
  simp [archiveParameterO,signed_word_map,pair_word_map,List.map_append,mapOp,archiveMapPair]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
