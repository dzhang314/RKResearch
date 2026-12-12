module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OpeningDeckRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1TerminalSources

@[expose] public section

/-! The three nodal entries of each actual ordinary center-one row.
The same two opening marks and the same two suffix marks act on
the signed hop, head, and shift respectively. No pivot or row
coefficient evaluation occurs in this read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0
open VerticalCenter2Suffix (ordinaryPair omitThree finishWord readSuffix ordinary_nodal_suffix)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneOrdinaryDefectExpr (E : Fin 3→Expr) : Expr :=
  centerOneMiddleX ⊠ E 2

def centerOneOrdinaryNodalExpr (P : Fin 3→Pair Expr) (S : Fin 3→Expr)
    (r0 d : Expr) (i : Fin 3) : CenterNodal Expr :=
  let h:=centerOneOpeningWordExpr P S centerOneTerminalHop i
  let e:=centerOneOpeningWordExpr P S centerOneTerminalHead i
  let j:=centerOneOpeningWordExpr P S centerOneTerminalShift i
  ⟨r0 ⊠ h,
    (.coeff (-1) r0) ⊠ j ⊟ d ⊠ e,
    (.coeff (-1) ((P i).z)) ⊠ d ⊠ h⟩

variable {R : Type*} [CommRing R]

def readCenterOneNodal (g : R) (a : CenterNodal Expr) : CenterNodal R :=
  ⟨Packing.read g a.main,Packing.read g a.eCorrection,Packing.read g a.oCorrection⟩

theorem actual_center_one_ordinary_defect_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) :
    -g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2=
      Packing.read g (centerOneOrdinaryDefectExpr (centerOneCompactRawThree C)) := by
  have h2 : archiveRawNormalizedR g (559:R) (1:R) 2=
      Packing.read g (centerOneCompactRawThree C 2) :=
    actual_center_one_compact_raw_three_of_fit g C fit 2
  have x : Packing.read g centerOneMiddleX=g := by
    simp [centerOneMiddleX,Packing.read,IntegerPolyRootReplay.eval]
  rw [center_one_defect,h2]
  simp only [centerOneOrdinaryDefectExpr,Packing.read,x]

/-- If the suffix is later represented by three remainders, this
same theorem can use those reads without rebuilding any word. -/
theorem center_one_ordinary_nodal_of_reads (g : R) (p : Fin 6→Pair R)
    (P : Fin 3→Pair Expr) (openRead : CenterOneOpeningPairFits g p P)
    (S : Fin 3→Expr) (suffixRead : CenterOneSuffixReads g p S)
    (r0 d : Expr) (fifth : (p 5).z=Packing.read g r0)
    (dval : R) (defect : dval=Packing.read g d) (i : Fin 3) :
    archiveCenterNodal 1 g (1:R) p dval (omitThree i)=
      readCenterOneNodal g (centerOneOrdinaryNodalExpr P S r0 d i) := by
  have zz : (ordinaryPair p i).z=Packing.read g (P i).z :=
    congrArg Pair.z (openRead i)
  have h : finishWord p i (readSuffix g p (signedArchiveFlow g (1:R) [none]))=
      Packing.read g (centerOneOpeningWordExpr P S centerOneTerminalHop i) :=
    center_one_finish_word_of_reads g p P openRead S suffixRead _ _
      (center_one_terminal_hop_read g) i
  have e : finishWord p i (readSuffix g p (signedArchiveFlow g (1:R) []))=
      Packing.read g (centerOneOpeningWordExpr P S centerOneTerminalHead i) :=
    center_one_finish_word_of_reads g p P openRead S suffixRead _ _
      (center_one_terminal_head_read g) i
  have j : finishWord p i (readSuffix g p (moment (verticalShiftQuot g (1:R) 1)))=
      Packing.read g (centerOneOpeningWordExpr P S centerOneTerminalShift i) :=
    center_one_finish_word_of_reads g p P openRead S suffixRead _ _
      (center_one_terminal_shift_read g) i
  simpa only [readCenterOneNodal,centerOneOrdinaryNodalExpr,Packing.read,
    Int.cast_neg,Int.cast_one,neg_one_mul,h,e,j,zz,fifth,defect] using
    ordinary_nodal_suffix (1:Fin 3) g (1:R) p dval i

theorem actual_center_one_ordinary_nodal_of_suffix_reads (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (S : Fin 3→Expr)
    (suffixRead : CenterOneSuffixReads g (archiveRawReducedDeck g (559:R) (1:R)) S)
    (i : Fin 3) :
    archiveCenterNodal 1 g (1:R) (archiveRawReducedDeck g (559:R) (1:R))
      (-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2) (omitThree i)=
      readCenterOneNodal g (centerOneOrdinaryNodalExpr
        (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C)) S
        (centerOneCompactRawThree C 0) (centerOneOrdinaryDefectExpr (centerOneCompactRawThree C)) i) :=
  center_one_ordinary_nodal_of_reads g (archiveRawReducedDeck g (559:R) (1:R))
    (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C))
    (actual_center_one_opening_pairs_of_fit g C fit) S suffixRead
    (centerOneCompactRawThree C 0) (centerOneOrdinaryDefectExpr (centerOneCompactRawThree C))
    (actual_center_one_fifth_z_of_fit g C fit)
    (-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2)
    (actual_center_one_ordinary_defect_of_fit g C fit) i

theorem actual_center_one_ordinary_nodal_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (i : Fin 3) :
    archiveCenterNodal 1 g (1:R) (archiveRawReducedDeck g (559:R) (1:R))
      (-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2) (omitThree i)=
      readCenterOneNodal g (centerOneOrdinaryNodalExpr
        (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C))
        (centerOneSuffixProducts C (centerOneCompactRawThree C))
        (centerOneCompactRawThree C 0) (centerOneOrdinaryDefectExpr (centerOneCompactRawThree C)) i) :=
  actual_center_one_ordinary_nodal_of_suffix_reads g C fit
    (centerOneSuffixProducts C (centerOneCompactRawThree C))
    (actual_center_one_suffix_products_of_fit g C fit) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
