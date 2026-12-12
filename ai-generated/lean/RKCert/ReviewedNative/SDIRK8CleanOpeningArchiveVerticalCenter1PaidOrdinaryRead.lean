module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ReducedSuffixCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OrdinaryAZRead
import RKCert.ReviewedNative.SmallIntegerRootResidue
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Actual words and ordinary A/doubled Z using the checked raw
cofactors and suffix residues. A row can supply shorter word
representatives without changing the actual tableau. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0 NormalizedTable
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter2Suffix (ordinaryPair ordinaryA ordinaryZ omitThree finishWord readSuffix ordinary_nodal_suffix)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOnePaidOrdinaryPairs : Fin 3→Pair Expr :=
  ![⟨.coeff 560 centerOneMiddleX,centerOneMiddleOne⟩,
    ⟨.coeff 1119 centerOneMiddleX,centerOneMiddleOne⟩,
    ⟨centerOneMiddleX ⊠
        (.coeff (centerOneMiddleGuard % 1031) (centerOnePaidRawExpr 1) ⊟
          .coeff 556 (centerOnePaidRawExpr 0)),centerOnePaidRawExpr 0⟩]

def centerOnePaidWordExpr (T : ℕ→Expr) (i : Fin 3) : Expr :=
  centerOneOpeningWordExpr centerOnePaidOrdinaryPairs centerOneReducedSuffixExprs T i

def centerOnePaidNodalOfWords (i : Fin 3) (H E J : Expr) : CenterNodal Expr :=
  let r0:=centerOnePaidRawExpr 0
  let d:=centerOneOrdinaryDefectExpr centerOnePaidRawExpr
  let z:=(centerOnePaidOrdinaryPairs i).z
  ⟨r0 ⊠ H,(.coeff (-1) r0) ⊠ J ⊟ d ⊠ E,(.coeff (-1) z) ⊠ d ⊠ H⟩

variable {R : Type*} [CommRing R]

theorem actual_center_one_paid_opening_pairs (f : PointField→+*R) (g : R) :
    CenterOneOpeningPairFits g (archiveRawReducedDeck g (559:R) (1:R))
      centerOnePaidOrdinaryPairs := by
  have h:=actual_center_one_opening_pairs_of_reads g centerOnePaidRawExpr
    (actual_center_one_paid_raw_expr f g 0) (actual_center_one_paid_raw_expr f g 1)
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · refine (h 2).trans ?_
    have hg : ((centerOneMiddleGuard % 1031 : ℤ):R)=(centerOneMiddleGuard:R) :=
      SmallResidue.cast_emod 1031 centerOneMiddleGuard (prime_int_zero f)
    change (⟨Packing.read g (centerOneMiddleX ⊠
        (.coeff centerOneMiddleGuard (centerOnePaidRawExpr 1) ⊟ .coeff 556 (centerOnePaidRawExpr 0))),
        Packing.read g (centerOnePaidRawExpr 0)⟩ : Pair R)=
      ⟨Packing.read g (centerOneMiddleX ⊠
        (.coeff (centerOneMiddleGuard % 1031) (centerOnePaidRawExpr 1) ⊟ .coeff 556 (centerOnePaidRawExpr 0))),
        Packing.read g (centerOnePaidRawExpr 0)⟩
    simp only [Packing.read,hg]

abbrev CenterOnePaidWordReads (g : R) (i : Fin 3) (H E J : Expr) : Prop :=
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  finishWord p i (readSuffix g p (signedArchiveFlow g (1:R) [none]))=Packing.read g H ∧
    finishWord p i (readSuffix g p (signedArchiveFlow g (1:R) []))=Packing.read g E ∧
    finishWord p i (readSuffix g p (moment (verticalShiftQuot g (1:R) 1)))=Packing.read g J

private theorem center_one_paid_word_of_terminal_read (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (t : ℕ→R) (T : ℕ→Expr)
    (tRead : ∀k≤4,t k=Packing.read g (T k)) (i : Fin 3) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    finishWord p i (readSuffix g p t)=Packing.read g (centerOnePaidWordExpr T i) :=
  center_one_finish_word_of_reads g (archiveRawReducedDeck g (559:R) (1:R))
    centerOnePaidOrdinaryPairs (actual_center_one_paid_opening_pairs f g)
    centerOneReducedSuffixExprs (actual_center_one_reduced_suffix_reads f g root) t T tRead i

theorem actual_center_one_paid_word_reads (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) (i : Fin 3) :
    CenterOnePaidWordReads g i (centerOnePaidWordExpr centerOneTerminalHop i)
      (centerOnePaidWordExpr centerOneTerminalHead i) (centerOnePaidWordExpr centerOneTerminalShift i) :=
  ⟨center_one_paid_word_of_terminal_read f g root _ _ (center_one_terminal_hop_read g) i,
    center_one_paid_word_of_terminal_read f g root _ _ (center_one_terminal_head_read g) i,
    center_one_paid_word_of_terminal_read f g root _ _ (center_one_terminal_shift_read g) i⟩

private theorem actual_center_one_paid_nodal_of_word_reads (f : PointField→+*R) (g : R)
    (i : Fin 3) (H E J : Expr) (words : CenterOnePaidWordReads g i H E J) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    archiveCenterNodal 1 g (1:R) p d (omitThree i)=
      readCenterOneNodal g (centerOnePaidNodalOfWords i H E J) := by
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
  have fifth : (p 5).z=Packing.read g (centerOnePaidRawExpr 0) :=
    actual_center_one_paid_raw_expr f g 0
  have z : (ordinaryPair p i).z=Packing.read g (centerOnePaidOrdinaryPairs i).z :=
    congrArg Pair.z (actual_center_one_paid_opening_pairs f g i)
  have hd : d=Packing.read g (centerOneOrdinaryDefectExpr centerOnePaidRawExpr) := by
    have h2 : archiveRawNormalizedR g (559:R) (1:R) 2=Packing.read g (centerOnePaidRawExpr 2) :=
      actual_center_one_paid_raw_expr f g 2
    have x : Packing.read g centerOneMiddleX=g := by
      simp [centerOneMiddleX,Packing.read,IntegerPolyRootReplay.eval]
    change -g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2=_
    rw [center_one_defect,h2]
    simp only [centerOneOrdinaryDefectExpr,Packing.read,x]
  obtain ⟨h,e,j⟩:=words
  change finishWord p i (readSuffix g p (signedArchiveFlow g (1:R) [none]))=Packing.read g H at h
  change finishWord p i (readSuffix g p (signedArchiveFlow g (1:R) []))=Packing.read g E at e
  change finishWord p i (readSuffix g p (moment (verticalShiftQuot g (1:R) 1)))=Packing.read g J at j
  change archiveCenterNodal 1 g (1:R) p d (omitThree i)=
    readCenterOneNodal g (centerOnePaidNodalOfWords i H E J)
  simpa only [centerOnePaidNodalOfWords,readCenterOneNodal,Packing.read,Int.cast_neg,Int.cast_one,
    neg_one_mul,h,e,j,fifth,z,hd] using ordinary_nodal_suffix (1:Fin 3) g (1:R) p d i

theorem actual_center_one_paid_AZ_of_word_reads (f : PointField→+*R) (g : R)
    (i : Fin 3) (H E J : Expr) (words : CenterOnePaidWordReads g i H E J) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    let N:=centerOnePaidNodalOfWords i H E J
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d i=
      Packing.read g (centerOneOrdinaryAExpr (centerOnePaidOrdinaryPairs i) N) ∧
    2*ordinaryZ 1 g (1:R) p d i=
      Packing.read g (centerOneOrdinaryDoubleZExpr (centerOnePaidOrdinaryPairs i) N) :=
  center_one_ordinary_AZ_of_reads g (archiveRawReducedDeck g (559:R) (1:R))
    (-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2) i
    (centerOnePaidOrdinaryPairs i) (actual_center_one_paid_opening_pairs f g i)
    (centerOnePaidNodalOfWords i H E J)
    (actual_center_one_paid_nodal_of_word_reads f g i H E J words)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
