module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SuffixTerminalRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two actual opening marks in the selected ordinary rows.
The shared suffix is read at 2, 1, 0; the terminal source is
consequently used only through index 4. This is a
word read, not a new row, minor, or determinant evaluation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (firstMark secondMark omitThree ordinaryPair finishWord readSuffix twoMarks)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneFirstOpeningTap (i : Fin 3) : Fin 3 := ![1,0,0] i
def centerOneSecondOpeningTap (i : Fin 3) : Fin 3 := ![2,2,1] i

private theorem center_one_opening_first_mark (i : Fin 3) :
    firstMark i=archiveOpeningIndex (omitThree (centerOneFirstOpeningTap i)) := by
  fin_cases i <;> rfl

private theorem center_one_opening_second_mark (i : Fin 3) :
    secondMark i=archiveOpeningIndex (omitThree (centerOneSecondOpeningTap i)) := by
  fin_cases i <;> rfl

def centerOneOpeningWordExpr (P : Fin 3→Pair Expr) (S : Fin 3→Expr) (T : ℕ→Expr)
    (i : Fin 3) : Expr :=
  let a:=P (centerOneFirstOpeningTap i)
  let b:=P (centerOneSecondOpeningTap i)
  .coeff 2 (a.z ⊠ b.z ⊠ centerOneSuffixTerminalExpr S T 2) ⊟
    (a.z ⊠ b.x ⊞ a.x ⊠ b.z) ⊠ centerOneSuffixTerminalExpr S T 1 ⊞
    a.x ⊠ b.x ⊠ centerOneSuffixTerminalExpr S T 0

variable {R : Type*} [CommRing R]

def readCenterOneOpeningPair (g : R) (a : Pair Expr) : Pair R :=
  ⟨Packing.read g a.x,Packing.read g a.z⟩

abbrev CenterOneOpeningPairFits (g : R) (p : Fin 6→Pair R) (P : Fin 3→Pair Expr) : Prop :=
  ∀i,ordinaryPair p i=readCenterOneOpeningPair g (P i)

/-- Both marks are taken from the exact ordinary pairs selected by
the stock firstMark and secondMark, never from a repaired row. -/
theorem center_one_finish_word_of_reads (g : R) (p : Fin 6→Pair R) (P : Fin 3→Pair Expr)
    (openRead : CenterOneOpeningPairFits g p P) (S : Fin 3→Expr)
    (sRead : CenterOneSuffixReads g p S) (t : ℕ→R) (T : ℕ→Expr)
    (tRead : ∀k≤4,t k=Packing.read g (T k)) (i : Fin 3) :
    finishWord p i (readSuffix g p t)=Packing.read g (centerOneOpeningWordExpr P S T i) := by
  have a : p (firstMark i)=readCenterOneOpeningPair g (P (centerOneFirstOpeningTap i)) := by
    rw [center_one_opening_first_mark]
    exact openRead (centerOneFirstOpeningTap i)
  have b : p (secondMark i)=readCenterOneOpeningPair g (P (centerOneSecondOpeningTap i)) := by
    rw [center_one_opening_second_mark]
    exact openRead (centerOneSecondOpeningTap i)
  have h0:=center_one_suffix_terminal_of_products g p S sRead t T tRead 0 (Nat.zero_le 2)
  have h1:=center_one_suffix_terminal_of_products g p S sRead t T tRead 1 (Nat.le_succ 1)
  have h2:=center_one_suffix_terminal_of_products g p S sRead t T tRead 2 le_rfl
  change twoMarks (p (firstMark i)) (p (secondMark i)) (readSuffix g p t)=_
  rw [a,b]
  unfold twoMarks
  rw [h0,h1,h2]
  simp only [centerOneOpeningWordExpr,readCenterOneOpeningPair,Packing.read,Int.cast_ofNat]
  ring

theorem actual_center_one_finish_word_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (P : Fin 3→Pair Expr)
    (openRead : CenterOneOpeningPairFits g (archiveRawReducedDeck g (559:R) (1:R)) P)
    (t : ℕ→R) (T : ℕ→Expr) (tRead : ∀k≤4,t k=Packing.read g (T k)) (i : Fin 3) :
    finishWord (archiveRawReducedDeck g (559:R) (1:R)) i
      (readSuffix g (archiveRawReducedDeck g (559:R) (1:R)) t)=
      Packing.read g (centerOneOpeningWordExpr P
        (centerOneSuffixProducts C (centerOneCompactRawThree C)) T i) :=
  center_one_finish_word_of_reads g (archiveRawReducedDeck g (559:R) (1:R)) P openRead
    (centerOneSuffixProducts C (centerOneCompactRawThree C)) (actual_center_one_suffix_products_of_fit g C fit)
    t T tRead i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
