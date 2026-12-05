module

public import RKCert.ReviewedNative.PolynomialFixedCapBilinear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveBalancedLeading
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveFourthCofactors
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The calibration cell cap is three, so the three original
bilinear rows have cap six. Read every signed deleted-column
cofactor at cap eighteen without any division or cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut RegularClock
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

def leadingArchiveBilinearRows (g u : R) : Fin 3→Bi R :=
  let t:=leadingArchiveCells g u [none]
  ![strictForm t,mixedForm (leadingArchiveCells g u []) t,
    mixedForm (leadingArchiveCells g u [some 0]) t]

def leadingArchivedRawClockCofactors (g u : R) : Fin 4→R :=
  archiveDeletedColumns (leadingArchiveBilinearRows g u)

theorem archive_bilinear_rows_top (g u : R) (i : Fin 3) :
    BiAtCap (archiveBilinearRows (C g) (C u) X i) 6
      (leadingArchiveBilinearRows g u i) := by
  have m : NineAtCap (archiveCells (C g) (C u) X []) 3 (leadingArchiveCells g u []) :=
    fun i j=>(archive_calibration_cells_top g u i j).1
  have c : NineAtCap (archiveCells (C g) (C u) X [some 0]) 3
      (leadingArchiveCells g u [some 0]) :=
    fun i j=>(archive_calibration_cells_top g u i j).2.1
  have t : NineAtCap (archiveCells (C g) (C u) X [none]) 3
      (leadingArchiveCells g u [none]) :=
    fun i j=>(archive_calibration_cells_top g u i j).2.2
  fin_cases i
  · exact strictForm_read t
  · exact mixedForm_read m t
  · exact mixedForm_read c t

/-- The four reads retain the original column order zz,xz,zx,xx
and the alternating +,-,+,- signed-deletion convention. -/
theorem archive_deleted_columns_top (r : Fin 3→Bi R[X]) (s : Fin 3→Bi R) (d : ℕ)
    (h : ∀ i,BiAtCap (r i) d (s i)) (i : Fin 4) :
    AtCap (archiveDeletedColumns r i) (d+(d+d)) (archiveDeletedColumns s i) := by
  have a := segre_get_read (r:=r) (s:=s) Bi.zz Bi.zz (fun i=>(h i).1)
  have b := segre_get_read (r:=r) (s:=s) Bi.xz Bi.xz (fun i=>(h i).2.1)
  have c := segre_get_read (r:=r) (s:=s) Bi.zx Bi.zx (fun i=>(h i).2.2.1)
  have e := segre_get_read (r:=r) (s:=s) Bi.xx Bi.xx (fun i=>(h i).2.2.2)
  fin_cases i
  · exact segre_det_read b c e
  · exact PolynomialCapRead.neg (segre_det_read a c e)
  · exact segre_det_read a b e
  · exact PolynomialCapRead.neg (segre_det_read a b c)

/-- This is the literal *raw* archived cofactor, not any
guard-deflated or divided cofactor. -/
theorem archive_raw_cofactors_top (g u : R) (i : Fin 4) :
    AtCap (archivedRawClockCofactors (C g) (C u) X i) 18
      (leadingArchivedRawClockCofactors g u i) :=
  archive_deleted_columns_top _ _ 6 (archive_bilinear_rows_top g u) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
