module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalWordPairs
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalWordPairs
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CommonBareBracket
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.Ring

@[expose] public section

/-! One 28-slot carry of the already linked common terminal
word. The fourth mark is moved first by exact commutation,
so its six-tap correction is not expanded repeatedly. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord VerticalCenter0Deck VerticalCenter2Suffix
open VerticalCenter2Row0 (row0P2 p2_scale)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0TerminalData
open NormalizedTable (PointField)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def terminalOffsetWordExpr : List (Pair Expr)→ℕ→Expr
  | [],j=>.atom [(mass (j+3):ℤ)]
  | p::w,j=>.coeff (j+1:ℕ) (p.z ⊠ terminalOffsetWordExpr w (j+1)) ⊟ p.x ⊠ terminalOffsetWordExpr w j

private def terminalWordExpr : Expr :=
  terminalOffsetWordExpr [terminalWordP4,terminalWordP0,terminalWordP1,terminalWordP2,terminalWordP3] 0

private theorem read_offset_word_expr (x : R) (w : List (Pair Expr)) (j : ℕ) :
    Packing.read x (terminalOffsetWordExpr w j)=
      readTerminal x (w.map (fun p=>some (readTerminalPair x p))) (fun k=>(mass (k+3):R)) j := by
  induction w generalizing j with
  | nil=>simp [terminalOffsetWordExpr,Packing.read,IntegerPolyRootReplay.eval,readTerminal]
  | cons p w ih=>
    simp only [terminalOffsetWordExpr,Packing.read,List.map_cons,readTerminal,ih,Int.cast_natCast,readTerminalPair]
    ring

private theorem move_word_mark_to_end (g : R) (a : Pair R) (w : List (Pair R))
    (T : ℕ→R) (j : ℕ) :
    readTerminal g (some a::w.map some) T j=
      readTerminal g (w.map some++[some a]) T j := by
  induction w generalizing j with
  | nil=>rfl
  | cons b w ih=>
    simp only [List.map_cons,List.cons_append]
    rw [swap_marks g a b (w.map some) T j]
    change ((j+1:ℕ):R)*b.z*readTerminal g (some a::w.map some) T (j+1)-
      b.x*readTerminal g (some a::w.map some) T j=
      ((j+1:ℕ):R)*b.z*readTerminal g (w.map some++[some a]) T (j+1)-
        b.x*readTerminal g (w.map some++[some a]) T j
    rw [ih (j+1),ih j]

private theorem read_terminal_word_expr (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    Packing.read x terminalWordExpr=
      readTerminal x ((centerZeroCoreWordPairs x).map some) (fun j=>(mass (j+3):R)) 0 := by
  let r:=archiveRawNormalizedR x (559:R) 0
  let p₀ : Pair R:=⟨x*(1+559),1⟩
  let p₁ : Pair R:=⟨x*(1+2*559),1⟩
  let p₂:=row0P2 x (559:R) (r 2) (r 3)
  let p₃:=centerZeroCoreThird x
  let p₄:=centerZeroClearedFourth x (559:R) (centerZeroTerminalB x) (centerZeroTerminalN x)
  let t (j : ℕ):= (mass (j+3):R)
  have read : Packing.read x terminalWordExpr=
      readTerminal x (some p₄::[p₀,p₁,p₂,p₃].map some) t 0 := by
    have h:=read_offset_word_expr x [terminalWordP4,terminalWordP0,terminalWordP1,terminalWordP2,terminalWordP3] 0
    simp only [List.map_cons,List.map_nil,read_word_4 f x root,read_word_0,read_word_1,
      read_word_2 f x root,read_word_3] at h
    exact h
  exact read.trans (move_word_mark_to_end x p₄ [p₀,p₁,p₂,p₃] t 0)

private theorem read_scaled_terminal_marks (g : R) (w : List (R×Pair R)) (T : ℕ→R) (j : ℕ) :
    readTerminal g (w.map (fun sp=>some (archiveScalePair sp.1 sp.2))) T j=
      (w.map Prod.fst).prod*readTerminal g (w.map (fun sp=>some sp.2)) T j := by
  induction w generalizing j with
  | nil=>simp [readTerminal]
  | cons pair w ih=>
    obtain ⟨s,p⟩:=pair
    simp only [List.map_cons,List.prod_cons,readTerminal,ih]
    simp only [archiveScalePair]
    ring

private theorem scale_mark_one (p : Pair R) : archiveScalePair (1:R) p=p := by
  cases p
  simp only [archiveScalePair,one_mul]

private theorem word_check :
    equalCheck
      2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913024
      terminalWordExpr (terminalCarryRhs wordRemainder wordQuotient wordCarry)=true := by
  decide

/-- The exact common word on the unscaled pairs, after the
twelve-D scale and S head have been independently linked. -/
theorem read_center_zero_core_terminal_word (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    readTerminal x ((centerZeroCoreWordPairs x).map some) (fun j=>(mass (j+3):R)) 0=
      IntegerPolyRootReplay.eval wordRemainder x :=
  (read_terminal_word_expr f x root).symm.trans (read_terminal_carry f x root word_check)

/-- The actual literal terminal bracket. The explicit r₀
condition is provided by the physical cube quotient's residue;
this theorem never infers it from an unrelated cubic root. -/
theorem literal_center_zero_terminal_word_read (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) (zero : archiveRawNormalizedR x (559:R) 0 0=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    let N:=centerZeroTerminalN x
    let B:=centerZeroTerminalB x
    centerZeroFullBare x (literalCenterZeroTerminalDeck x (559:R) B N)=
      N*r 2*IntegerPolyRootReplay.eval wordRemainder x := by
  let r:=archiveRawNormalizedR x (559:R) 0
  let N:=centerZeroTerminalN x
  let B:=centerZeroTerminalB x
  let p:=literalCenterZeroTerminalDeck x (559:R) B N
  let p₀ : Pair R:=⟨x*(1+559),1⟩
  let p₁ : Pair R:=⟨x*(1+2*559),1⟩
  let p₂:=row0P2 x (559:R) (r 2) (r 3)
  let p₃:=centerZeroCoreThird x
  let p₄:=centerZeroClearedFourth x (559:R) B N
  have a₀ : p 0=p₀ := rfl
  have a₁ : p 1=p₁ := rfl
  have a₂ : p 2=archiveScalePair N p₂ := p2_scale x (559:R) N (r 2) (r 3)
  have a₃ : p 3=archiveScalePair (r 2) p₃ := literal_center_zero_short_third x zero
  have a₄ : p 4=p₄ := rfl
  let T (j : ℕ):=(mass (j+3):R)
  let w : List (R×Pair R):=[(1,p₀),(1,p₁),(N,p₂),(r 2,p₃),(1,p₄)]
  have scale : readTerminal x [some p₀,some p₁,some (archiveScalePair N p₂),
      some (archiveScalePair (r 2) p₃),some p₄] T 0=
        (N*r 2)*readTerminal x ((centerZeroCoreWordPairs x).map some) T 0 := by
    have h:=read_scaled_terminal_marks x w T 0
    simp only [w,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one,scale_mark_one] at h
    exact h
  change centerZeroFullBare x p=_
  unfold centerZeroFullBare
  rw [a₀,a₁,a₂,a₃,a₄,scale,read_center_zero_core_terminal_word f x root]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
