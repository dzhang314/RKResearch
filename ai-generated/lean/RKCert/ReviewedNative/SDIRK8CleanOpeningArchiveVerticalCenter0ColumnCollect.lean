module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column2Tail
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column3
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Collect the twelve already paid scalar reads, and lower only
the three ordinary cofactors into products of those atomic lists.
The prime reduction is functorial, with no new numeric decision. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveIntegerWedge
open NormalizedTable
open VerticalCenter2Coefficients (smallCoeffs eval_small_coeffs)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

def column2Data : Fin 3→ZP := ![column2aData,column2TailData 0,column2TailData 1]

def allColumnData (i : Fin 4) (j : Fin 3) : ZP :=
  ![column0Data,column1Data,column2Data,column3Data] i j

theorem actual_center_zero_all_entries (g : R) (i : Fin 4) (j : Fin 3) :
    normalizedEntry g (559:R) 0 i j=eval (allColumnData i j) g := by
  fin_cases i
  · exact actual_center_zero_column_zero g j
  · exact actual_center_zero_column_one g j
  · fin_cases j
    · exact actual_center_zero_column_two_a g
    · exact actual_center_zero_column_two_tail g (0:Fin 2)
    · exact actual_center_zero_column_two_tail g (1:Fin 2)
  · exact actual_center_zero_column_three g j

def compactColumn (i : Fin 4) : Segre.Col Expr :=
  ⟨.atom (allColumnData i 0),.atom (allColumnData i 1),.atom (allColumnData i 2)⟩

theorem actual_center_zero_compact_column (g : R) (i : Fin 4) :
    readColumn g (compactColumn i)=normalized g (559:R) 0 i := by
  let c:=normalized g (559:R) (0:R) i
  have a : c.a=eval (allColumnData i 0) g := actual_center_zero_all_entries g i 0
  have b : c.b=eval (allColumnData i 1) g := actual_center_zero_all_entries g i 1
  have d : c.c=eval (allColumnData i 2) g := actual_center_zero_all_entries g i 2
  change (⟨eval (allColumnData i 0) g,eval (allColumnData i 1) g,eval (allColumnData i 2) g⟩:Segre.Col R)=c
  rw [←a,←b,←d]

def compactFirstThree (i : Fin 3) : Expr :=
  ![determinantExpr (compactColumn 1) (compactColumn 2) (compactColumn 3),
    .coeff (-1) (determinantExpr (compactColumn 0) (compactColumn 2) (compactColumn 3)),
    determinantExpr (compactColumn 0) (compactColumn 1) (compactColumn 3)] i

private theorem read_compact_det (g : R) (i j k : Fin 4) :
    Packing.read g (determinantExpr (compactColumn i) (compactColumn j) (compactColumn k))=
      Segre.det (normalized g (559:R) 0 i) (normalized g (559:R) 0 j) (normalized g (559:R) 0 k) := by
  change Segre.det (readColumn g (compactColumn i)) (readColumn g (compactColumn j))
    (readColumn g (compactColumn k))=_
  simp only [actual_center_zero_compact_column]

theorem actual_center_zero_compact_cofactor (g : R) (i : Fin 3) :
    archiveRawNormalizedR g (559:R) 0 i.castSucc=Packing.read g (compactFirstThree i) := by
  let C:=normalized g (559:R) (0:R)
  fin_cases i
  · change Segre.det (C 1) (C 2) (C 3)=_
    exact (read_compact_det g 1 2 3).symm
  · change -Segre.det (C 0) (C 2) (C 3)=
      ((-1:ℤ):R)*Packing.read g (determinantExpr (compactColumn 0) (compactColumn 2) (compactColumn 3))
    simp only [read_compact_det,Int.cast_neg,Int.cast_one,neg_one_mul,C]
  · change Segre.det (C 0) (C 1) (C 3)=_
    exact (read_compact_det g 0 1 3).symm

def rawCenter0Residue (i : Fin 3) : ZP :=
  smallCoeffs (Packing.data (compactFirstThree i))

theorem actual_center_zero_cofactor_residue (f : PointField→+*R) (g : R) (i : Fin 3) :
    archiveRawNormalizedR g (559:R) 0 i.castSucc=eval (rawCenter0Residue i) g := by
  rw [rawCenter0Residue,eval_small_coeffs f,Packing.data_eval]
  exact actual_center_zero_compact_cofactor g i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
