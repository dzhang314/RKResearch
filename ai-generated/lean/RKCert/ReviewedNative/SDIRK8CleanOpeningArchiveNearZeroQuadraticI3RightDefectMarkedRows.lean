module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectMarkedBridge
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleTranspose
import Mathlib.Tactic.Ring

@[expose] public section

/-! The original two columns, strict and marked, using the already checked literal word bases. No transposition and no use of the empty word. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open ArchiveQ0 (rearHop dotFour)
open ArchiveQ0.FrontSlot (frontForm wordBasis)
open ArchiveQ0.ExteriorPencil (entry)
open GradedPathHeight.MiddlePencil (colCross)

variable {R : Type*} [CommRing R]

def quadraticI3RightMarkedCell (marked : Bool) (g u : R) (rear : Fin 4→R) (j : Fin 3) : R :=
  entry (if marked then quadraticR0ClockMatrix else quadraticR0StrictMatrix g) (frontForm g u j) rear

def quadraticI3RightMarkedRow (marked : Bool) (g u : R) (rear : Fin 4→R) (a b : R) : Bool→R
  | false => quadraticI3RightMarkedCell marked g u rear 0
  | true => a*quadraticI3RightMarkedCell marked g u rear 1-b*quadraticI3RightMarkedCell marked g u rear 2

theorem quadratic_I3_right_literal_marked_cell_read (marked : Bool) (g u v s : R) (j : Fin 3) :
    quadraticI3RightMarkedCell marked g u (fun i=>2*s*rearHop g v i) j=
      2*s*archiveCells g u v (if marked then [some 0] else [none]) 0 j := by
  cases marked
  · have h:=i3_cell_matrix_entry g u v [none] (by simp) 0 j
    rw [quadratic_r0_strict_word_basis] at h
    have hv : frontForm g v 0=rearHop g v := rfl
    simp only [quadraticI3RightMarkedCell,Bool.false_eq_true,ite_false,h,hv,entry,dotFour]
    ring
  · have h:=i3_cell_matrix_entry g u v [some 0] (by simp) 0 j
    rw [quadratic_r0_clock_word_basis] at h
    have hv : frontForm g v 0=rearHop g v := rfl
    simp only [quadraticI3RightMarkedCell,ite_true,h,hv,entry,dotFour]
    ring

theorem quadratic_I3_right_literal_marked_rows_read (g u v l s : R) (q : Fin 4→R) :
    let rear:=fun i=>2*s*rearHop g v i
    let t:=quadraticI3RightMarkedRow false g u rear (l*q 0) (l*q 1)
    let c:=quadraticI3RightMarkedRow true g u rear (l*q 0) (l*q 1)
    t false*c true-t true*c false=
      (4*l*s^2)*colCross (archiveCofactorTable g u v q [none]) (archiveCofactorTable g u v q [some 0]) := by
  dsimp only
  simp only [quadraticI3RightMarkedRow,quadratic_I3_right_literal_marked_cell_read,
    Bool.false_eq_true,ite_false,ite_true,colCross,archiveCofactorTable,archivePairedShift]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
