module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column2A
import Mathlib.Tactic.FinCases

@[expose] public section

/-! This first full-column checkpoint shares the scalar-read
proof with all later center-zero columns. The only finite
arithmetic here is the three indicated column-0 coordinates. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveIntegerWedge
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def packedCenter0Entry (i : Fin 4) (j : Fin 3) : Expr :=
  let p:=columnExpr 559 0 none (some (2,3)) i
  ![p.a,p.b,p.c] j

theorem exact_center_zero_entry_of_check {R : Type*} [CommRing R]
    (g : R) (i : Fin 4) (j : Fin 3) (a : ZP) {B : ℕ}
    (check : equalCheck B (packedCenter0Entry i j) (.atom a)=true) :
    normalizedEntry g (559:R) 0 i j=eval a g := by
  have h : readColumn g (columnExpr 559 0 none (some (2,3)) i)=normalized g (559:R) 0 i := by
    simpa only [Int.cast_ofNat,Int.cast_zero] using
      read_column_expr g 559 0 none (some (2,3)) trivial
        (by simpa only [Int.cast_zero] using W_zero_supported g) i
  have e := congrArg (fun c : Segre.Col R=>columnEntry c j) h
  have ed : columnEntry (readColumn g (columnExpr 559 0 none (some (2,3)) i)) j =
      Packing.read g (packedCenter0Entry i j) := by fin_cases j <;> rfl
  exact e.symm.trans (ed.trans (eq_of_packed g check))

def column0Data : Fin 3→ZP := ![[142592,-8986880,239746304,-3525688320,31312081920,-173185904640,593607168000,-1210750894080,1332353433600,-605845094400],[1996288,-106848000,2361698304,-28005411840,193787596800,-797354127360,1896652800000,-2381979156480,1211690188800],[998144,-52923136,1155805952,-13515866112,92085504000,-372832481280,874038251520,-1090015395840,565455421440]]

private theorem column0_checks (j : Fin 3) :
    equalCheck (2^128) (packedCenter0Entry 0 j) (.atom (column0Data j))=true := by
  fin_cases j <;> decide

theorem actual_center_zero_column_zero {R : Type*} [CommRing R]
    (g : R) (j : Fin 3) :
    normalizedEntry g (559:R) 0 0 j=eval (column0Data j) g :=
  exact_center_zero_entry_of_check g 0 j (column0Data j) (column0_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
