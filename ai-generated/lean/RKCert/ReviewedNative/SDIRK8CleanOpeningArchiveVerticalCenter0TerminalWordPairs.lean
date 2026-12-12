module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalCorrectionCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read just the five marked pairs in the short checked word.
The third pair is read only under the actual literal r₀=0.
The fourth correction is the signed cubic peel, not an
ordinary unpeeled suffix. No combined carry in this leaf. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter0Deck
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Sparse (allColumnData actual_center_zero_all_entries centerZeroGuard guard_cast)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0MomentModel (compactSExpr compactSRemainder read_compact_S_mod_cubic)
open VerticalCenter2Row0 (row0P2 row_pair_eq p2_scale)
open NormalizedTable (PointField)
open VerticalCenter0TerminalData
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerZeroTerminalN (x : R) : R := (-256*x)*Packing.read x compactSExpr

def centerZeroCoreThird (x : R) : Pair R :=
  let c:=normalized x (559:R) 0
  let z:=-(c 3).a
  ⟨(5-559)*x*z-x^2*(c 3).b+rearGuard (559:R)*x*(c 2).a,z⟩

noncomputable def centerZeroCoreWordPairs (x : R) : List (Pair R) :=
  let r:=archiveRawNormalizedR x (559:R) 0
  [⟨x*(1+559),1⟩,⟨x*(1+2*559),1⟩,row0P2 x (559:R) (r 2) (r 3),centerZeroCoreThird x,
    centerZeroClearedFourth x (559:R) (centerZeroTerminalB x) (centerZeroTerminalN x)]

def readTerminalPair (x : R) (p : Pair Expr) : Pair R :=
  ⟨Packing.read x p.x,Packing.read x p.z⟩

def terminalWordColumn (i : Fin 4) (j : Fin 3) : Expr := .atom (allColumnData i j)
def terminalWordN : Expr := .coeff (-256) (terminalX ⊠ .atom compactSRemainder)
def terminalWordScaleB : Expr := .atom scaleBRemainder
def terminalWordP0 : Pair Expr := ⟨.atom [0,1+559],terminalOne⟩
def terminalWordP1 : Pair Expr := ⟨.atom [0,1+2*559],terminalOne⟩
def terminalWordP2 : Pair Expr := ⟨terminalClockCut,terminalR2⟩

def terminalWordP3 : Pair Expr :=
  let z : Expr := .coeff (-1) (terminalWordColumn 3 0)
  ⟨.coeff (5-559) (terminalX ⊠ z) ⊟
    terminalX ⊠ terminalX ⊠ terminalWordColumn 3 1 ⊞
    .coeff centerZeroGuard (terminalX ⊠ terminalWordColumn 2 0),z⟩

def terminalWordP4 : Pair Expr :=
  let z := terminalWordN ⊠ (terminalR2 ⊠ terminalWordColumn 0 0 ⊞ terminalR3 ⊠ terminalWordColumn 1 0)
  let y := terminalWordN ⊠ (terminalR2 ⊠ terminalWordColumn 0 1 ⊞ terminalR3 ⊠ terminalWordColumn 1 1)
  ⟨(.atom [1,-5]) ⊠ z ⊟ terminalX ⊠ terminalX ⊠ y ⊞
    terminalWordScaleB ⊠ terminalCorrectionExpr,z⟩

def terminalWordPairExprs : List (Pair Expr) :=
  [terminalWordP0,terminalWordP1,terminalWordP2,terminalWordP3,terminalWordP4]

private theorem read_word_a (x : R) (i : Fin 4) :
    Packing.read x (terminalWordColumn i 0)=(normalized x (559:R) 0 i).a :=
  (actual_center_zero_all_entries x i 0).symm

private theorem read_word_b (x : R) (i : Fin 4) :
    Packing.read x (terminalWordColumn i 1)=(normalized x (559:R) 0 i).b :=
  (actual_center_zero_all_entries x i 1).symm

private theorem read_word_N (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    Packing.read x terminalWordN=centerZeroTerminalN x := by
  simp only [terminalWordN,Packing.read,read_terminal_X,centerZeroTerminalN,
    read_compact_S_mod_cubic f x root,Int.cast_neg,Int.cast_ofNat,mul_assoc]

private theorem read_word_0 (x : R) :
    readTerminalPair x terminalWordP0=⟨x*(1+559),1⟩ := by
  norm_num [readTerminalPair,terminalWordP0,terminalOne,Packing.read,IntegerPolyRootReplay.eval]

private theorem read_word_1 (x : R) :
    readTerminalPair x terminalWordP1=⟨x*(1+2*559),1⟩ := by
  norm_num [readTerminalPair,terminalWordP1,terminalOne,Packing.read,IntegerPolyRootReplay.eval]

private theorem read_word_2 (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    readTerminalPair x terminalWordP2=row0P2 x (559:R) (r 2) (r 3) := by
  apply row_pair_eq
  · exact read_terminal_clock_cut f x root
  · exact read_terminal_R2 f x root

private theorem read_word_3 (x : R) : readTerminalPair x terminalWordP3=centerZeroCoreThird x := by
  apply row_pair_eq
  · simp only [readTerminalPair,terminalWordP3,Packing.read,read_word_a,read_word_b,
      read_terminal_X,guard_cast,centerZeroCoreThird]
    norm_num
    ring
  · simp only [readTerminalPair,terminalWordP3,Packing.read,read_word_a,centerZeroCoreThird,
      Int.cast_neg,Int.cast_one,neg_one_mul]

private theorem read_word_4 (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    readTerminalPair x terminalWordP4=
      centerZeroClearedFourth x (559:R) (centerZeroTerminalB x) (centerZeroTerminalN x) := by
  have b : Packing.read x terminalWordScaleB=centerZeroTerminalB x :=
    (read_center_zero_terminal_B f x root).symm
  have leading : IntegerPolyRootReplay.eval [1,-5] x=1-5*x := by
    norm_num [IntegerPolyRootReplay.eval]
    ring
  apply row_pair_eq
  · simp only [readTerminalPair,terminalWordP4,leading,Packing.read,read_word_N f x root,
      read_terminal_R2 f x root,read_terminal_R3 f x root,read_word_a,read_word_b,
      read_terminal_X,b,read_center_zero_terminal_correction f x root,centerZeroClearedFourth,
      centerZeroFourthWithScale,mul_zero,add_zero,pow_two,mul_add,mul_assoc]
  · simp only [readTerminalPair,terminalWordP4,Packing.read,read_word_N f x root,
      read_terminal_R2 f x root,read_terminal_R3 f x root,read_word_a,centerZeroClearedFourth,
      centerZeroFourthWithScale,mul_add,mul_assoc]

theorem read_center_zero_terminal_word_pairs (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    terminalWordPairExprs.map (readTerminalPair x)=centerZeroCoreWordPairs x := by
  simp only [terminalWordPairExprs,centerZeroCoreWordPairs,List.map_cons,List.map_nil,
    read_word_0,read_word_1,read_word_2 f x root,read_word_3,read_word_4 f x root]

/-- The physical r₀=0 residue forces the genuinely unmarked
third slot to have this r₂ factor. No r₂ division is used. -/
theorem literal_center_zero_short_third (x : R) (zero : archiveRawNormalizedR x (559:R) 0 0=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    archiveRawReducedDeck x (559:R) 0 3=archiveScalePair (r 2) (centerZeroCoreThird x) := by
  let r:=archiveRawNormalizedR x (559:R) 0
  let c:=normalized x (559:R) 0
  let p:=reducedClockDeck x (559:R) 0 r
  have rz : r 0=0 := zero
  have z : (p 3).z=r 2*(-(c 3).a) := by
    change (reducedClockDeck x (559:R) 0 r 3).z=_
    rw [front_middle_denom_normalized,rz]
    simp only [zero_mul,neg_zero,zero_sub,c]
    ring
  apply row_pair_eq
  · change (reducedClockDeck x (559:R) 0 r 3).x=_
    rw [front_middle_numerator_normalized,rz,show (reducedClockDeck x (559:R) 0 r 3).z=_ from z]
    simp only [zero_mul,zero_add,centerZeroCoreThird,archiveScalePair,cut,c]
    ring
  · exact z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
