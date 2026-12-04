module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNodalScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The archive deck and fifth pair as functions of any supplied
clock cofactors. Multiplying all four cofactors scales precisely
the last four pairs and the fifth pair, with no nonzero inverse. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil

variable {R : Type*} [CommRing R]

def archiveCofactorTable (g u v : R) (q : Fin 4→R) (w : List (Option R)) : Two R :=
  archivePairedShift (archiveCells g u v w) ⟨q 1,q 0⟩ ⟨q 2,q 0⟩

def archiveCofactorMiddle (g u v : R) (q : Fin 4→R) (front : Bool) : Pair R :=
  let m:=archiveCofactorTable g u v q []
  let c:=archiveCofactorTable g u v q [some 0]
  let t:=archiveCofactorTable g u v q [none]
  if front then ⟨rowCross t c,rowCross t m⟩ else ⟨colCross t c,colCross t m⟩

def archiveCofactorDeck (g u v : R) (q : Fin 4→R) : Fin 6→Pair R :=
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q 1,q 0⟩,
    archiveCofactorMiddle g u v q true,archiveCofactorMiddle g u v q false,⟨q 0-q 2,q 0⟩]

def archiveCofactorFifth (g u v : R) (q : Fin 4→R) : Pair R :=
  let T:=archiveCofactorTable g u v q [none]
  ⟨T false true,q 0*T false false⟩

theorem archive_paired_shift_scale (M : NineCells R) (p q : Pair R) (h : R) (i j : Bool) :
    archivePairedShift M (archiveScalePair h p) (archiveScalePair h q) i j=
      (if i then h else 1)*(if j then h else 1)*archivePairedShift M p q i j := by
  cases i <;> cases j <;> simp [archivePairedShift,archiveScalePair] <;> ring

theorem archive_cofactor_table_scale (g u v h : R) (q : Fin 4→R) (w : List (Option R)) (i j : Bool) :
    archiveCofactorTable g u v (fun k=>h*q k) w i j=
      (if i then h else 1)*(if j then h else 1)*archiveCofactorTable g u v q w i j :=
  archive_paired_shift_scale (archiveCells g u v w) ⟨q 1,q 0⟩ ⟨q 2,q 0⟩ h i j

private theorem archive_cofactor_row_cross_scale (g u v h : R) (q : Fin 4→R)
    (w z : List (Option R)) :
    rowCross (archiveCofactorTable g u v (fun k=>h*q k) w)
      (archiveCofactorTable g u v (fun k=>h*q k) z)=
      h*rowCross (archiveCofactorTable g u v q w) (archiveCofactorTable g u v q z) := by
  simp [rowCross,archive_cofactor_table_scale g u v h q]
  ring

private theorem archive_cofactor_col_cross_scale (g u v h : R) (q : Fin 4→R)
    (w z : List (Option R)) :
    colCross (archiveCofactorTable g u v (fun k=>h*q k) w)
      (archiveCofactorTable g u v (fun k=>h*q k) z)=
      h*colCross (archiveCofactorTable g u v q w) (archiveCofactorTable g u v q z) := by
  simp [colCross,archive_cofactor_table_scale g u v h q]
  ring

theorem archive_cofactor_middle_scale (g u v h : R) (q : Fin 4→R) (front : Bool) :
    archiveCofactorMiddle g u v (fun k=>h*q k) front=archiveScalePair h
      (archiveCofactorMiddle g u v q front) := by
  cases front
  · simp [archiveCofactorMiddle,archiveScalePair,archive_cofactor_col_cross_scale g u v h q]
  · simp [archiveCofactorMiddle,archiveScalePair,archive_cofactor_row_cross_scale g u v h q]

theorem archive_cofactor_deck_scale (g u v h : R) (q : Fin 4→R) :
    archiveCofactorDeck g u v (fun k=>h*q k)=archiveRescaleDeck h (archiveCofactorDeck g u v q) := by
  funext j
  fin_cases j
  · change (⟨g*(1+u),1⟩ : Pair R)=archiveScalePair 1 ⟨g*(1+u),1⟩
    simp [archiveScalePair]
  · change (⟨g*(1+2*u),1⟩ : Pair R)=archiveScalePair 1 ⟨g*(1+2*u),1⟩
    simp [archiveScalePair]
  · rfl
  · exact archive_cofactor_middle_scale g u v h q true
  · exact archive_cofactor_middle_scale g u v h q false
  · change (⟨h*q 0-h*q 2,h*q 0⟩ : Pair R)=archiveScalePair h ⟨q 0-q 2,q 0⟩
    simp only [archiveScalePair,mul_sub]

theorem archive_cofactor_fifth_scale (g u v h : R) (q : Fin 4→R) :
    archiveCofactorFifth g u v (fun k=>h*q k)=archiveScalePair h (archiveCofactorFifth g u v q) := by
  simp [archiveCofactorFifth,archiveScalePair,archive_cofactor_table_scale g u v h q,mul_assoc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
