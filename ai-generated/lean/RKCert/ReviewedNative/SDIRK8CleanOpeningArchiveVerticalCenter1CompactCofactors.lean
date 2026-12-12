module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSparseIntegerWedgeRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Symbolic compact cofactor collector at the fixed center-one
section. Twelve actual scalar reads are hypotheses. Exactly the
first three stock signed cofactors are exposed; there is no
numerical check, residue evaluation, or choice of a pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveIntegerWedge NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

abbrev CenterOneColumnFits {R : Type*} [CommRing R]
    (g : R) (C : Fin 4→Fin 3→ZP) : Prop :=
  ∀i j,normalizedEntry g (559:R) (1:R) i j=eval (C i j) g

def centerOneCompactColumn (C : Fin 4→Fin 3→ZP) (i : Fin 4) : Segre.Col Expr :=
  ⟨.atom (C i 0),.atom (C i 1),.atom (C i 2)⟩

def centerOneCompactRawThree (C : Fin 4→Fin 3→ZP) (i : Fin 3) : Expr :=
  let P:=centerOneCompactColumn C
  ![determinantExpr (P 1) (P 2) (P 3),
    .coeff (-1) (determinantExpr (P 0) (P 2) (P 3)),
    determinantExpr (P 0) (P 1) (P 3)] i

def centerOneCompactRawPolynomial (C : Fin 4→Fin 3→ZP) (i : Fin 3) : ZP :=
  Packing.data (centerOneCompactRawThree C i)

variable {R : Type*} [CommRing R]

theorem actual_center_one_compact_column_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (i : Fin 4) :
    readColumn g (centerOneCompactColumn C i)=normalized g (559:R) (1:R) i := by
  have a : (normalized g (559:R) (1:R) i).a=eval (C i 0) g := fit i 0
  have b : (normalized g (559:R) (1:R) i).b=eval (C i 1) g := fit i 1
  have c : (normalized g (559:R) (1:R) i).c=eval (C i 2) g := fit i 2
  change (⟨eval (C i 0) g,eval (C i 1) g,eval (C i 2) g⟩:Segre.Col R)=_
  rw [←a,←b,←c]

private theorem read_center_one_compact_det (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (i j k : Fin 4) :
    Packing.read g (determinantExpr (centerOneCompactColumn C i)
      (centerOneCompactColumn C j) (centerOneCompactColumn C k))=
      Segre.det (normalized g (559:R) (1:R) i)
        (normalized g (559:R) (1:R) j) (normalized g (559:R) (1:R) k) := by
  change Segre.det (readColumn g (centerOneCompactColumn C i))
    (readColumn g (centerOneCompactColumn C j)) (readColumn g (centerOneCompactColumn C k))=_
  simp only [actual_center_one_compact_column_of_fit g C fit]

/-- The three actual signs are +, −, +. The fourth cofactor does not
enter the selected read. -/
theorem actual_center_one_compact_raw_three_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (i : Fin 3) :
    archiveRawNormalizedR g (559:R) (1:R) i.castSucc=
      Packing.read g (centerOneCompactRawThree C i) := by
  let A:=normalized g (559:R) (1:R)
  let P:=centerOneCompactColumn C
  have h (a b c : Fin 4) :
      Packing.read g (determinantExpr (P a) (P b) (P c))=Segre.det (A a) (A b) (A c) :=
    read_center_one_compact_det g C fit a b c
  fin_cases i
  · change Segre.det (A 1) (A 2) (A 3)=Packing.read g (determinantExpr (P 1) (P 2) (P 3))
    exact (h 1 2 3).symm
  · change -Segre.det (A 0) (A 2) (A 3)=
      ((-1:ℤ):R)*Packing.read g (determinantExpr (P 0) (P 2) (P 3))
    rw [h 0 2 3]
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
  · change Segre.det (A 0) (A 1) (A 3)=Packing.read g (determinantExpr (P 0) (P 1) (P 3))
    exact (h 0 1 3).symm

theorem actual_center_one_compact_raw_polynomial_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (i : Fin 3) :
    archiveRawNormalizedR g (559:R) (1:R) i.castSucc=
      eval (centerOneCompactRawPolynomial C i) g := by
  rw [centerOneCompactRawPolynomial,Packing.data_eval]
  exact actual_center_one_compact_raw_three_of_fit g C fit i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
