module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClearedMarkedPairReads
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ShortThirdCarry
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CommonBareBracket
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! One coefficient read of the five-mark functional and one cubic
inverse, after all actual pair substitutions. The three row factors
are equal by the separately proved stencil identity. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut IntegralWord ArchiveQ0
open VerticalCenter2Model VerticalCenter2Suffix NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine

local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

private def head₀ : Pair Expr := ⟨.atom [0,560],.atom [1]⟩
private def head₁ : Pair Expr := ⟨.atom [0,1119],.atom [1]⟩
private def head₂ : Pair Expr := ⟨.atom [127,96,416],.atom [772,481,178]⟩
private def head₃ : Pair Expr := ⟨.atom [566,848,674],.atom [576,437,358]⟩
private def head₄ : Pair Expr := ⟨.atom [176,83,296],.atom [421,204,194]⟩
private def headDeck : List (Pair Expr) := [head₀,head₁,head₂,head₃,head₄]

private def readHeadExpr : List (Pair Expr)→ℕ→Expr
  | [],j=>.atom [(mass (j+1):ℤ)]
  | p::w,j=>.coeff (j+1:ℕ) (p.z ⊠ readHeadExpr w (j+1)) ⊟ p.x ⊠ readHeadExpr w j

private def ell : ZP := [741,417,621]
private def invCube : ZP := [967,696,593]

private theorem ell_check : checkLiteralClockCarry (readHeadExpr headDeck 0) 6 ell=true := by decide
private theorem inv_cube_check :
    checkLiteralClockCarry (.atom invCube ⊠ (.atom ell ⊠ .atom ell ⊠ .atom ell)) 6 [1]=true := by decide

variable {R : Type*} [CommRing R]

private def readPairHead (g : R) (p : Pair Expr) : Pair R := ⟨Packing.read g p.x,Packing.read g p.z⟩

private theorem read_marked_head_expr (g : R) (w : List (Pair Expr)) (j : ℕ) :
    Packing.read g (readHeadExpr w j)=
      readTerminal g (w.map (fun a=>some (readPairHead g a))) (fun k=>(mass (k+1):R)) j := by
  induction w generalizing j with
  | nil=>simp [readHeadExpr,Packing.read,IntegerPolyRootReplay.eval,readTerminal]
  | cons p w ih=>
    simp only [readHeadExpr,Packing.read,List.map_cons,readTerminal,ih,Int.cast_natCast,readPairHead]
    ring

theorem literal_cleared_bare_read (f : PointField→+*R) (x : R)
    (clean : (559:R)^2=1+2*559) (root : centerTwoCubic (559:R) x=0) (i : Fin 3) :
    let r:=archiveRawNormalizedR x (559:R) (2:R)
    let H:=semRead (f.comp orientedBase) x actualH2
    let B:=H*r 2
    let N:=481*x^2*orientedWeightedW f x
    centerTwoBareBracket x (literalClearedTerminalDeck x 559 B N) i=IntegerPolyRootReplay.eval [741,417,621] x := by
  let r:=archiveRawNormalizedR x (559:R) (2:R)
  let H:=semRead (f.comp orientedBase) x actualH2
  let B:=H*r 2
  let N:=481*x^2*orientedWeightedW f x
  let p:=literalClearedTerminalDeck x (559:R) B N
  have h₀ : readPairHead x head₀=p 0 := by
    change (⟨IntegerPolyRootReplay.eval [0,560] x,IntegerPolyRootReplay.eval [1] x⟩ : Pair R)=
      ⟨x*(1+559),1⟩
    simp [IntegerPolyRootReplay.eval]
    ring
  have h₁ : readPairHead x head₁=p 1 := by
    change (⟨IntegerPolyRootReplay.eval [0,1119] x,IntegerPolyRootReplay.eval [1] x⟩ : Pair R)=
      ⟨x*(1+2*559),1⟩
    simp [IntegerPolyRootReplay.eval]
    ring
  obtain ⟨h₂,h₄⟩:=literal_cleared_marked_pair_reads f x clean root
  have e₂ : readPairHead x head₂=p 2 := h₂.symm
  have e₃ : readPairHead x head₃=p 3 := (literal_short_third_pair_carry f x root).symm
  have e₄ : readPairHead x head₄=p 4 := h₄.symm
  have allHeads : headDeck.map (fun a=>some (readPairHead x a))=
      [some (p 0),some (p 1),some (p 2),some (p 3),some (p 4)] := by
    simp only [headDeck,List.map_cons,List.map_nil,h₀,h₁,e₂,e₃,e₄]
  change centerTwoBareBracket x p i=_
  rw [center_two_bare_bracket_full,centerTwoFullBare,←allHeads,←read_marked_head_expr]
  exact read_checked_literal_clock f x root ell_check

/-- One inverse of the cube of the exact common physical bare
factor. Neither the model nor the target ring needs to be a domain. -/
theorem literal_cleared_bare_unit (f : PointField→+*R) (x : R)
    (clean : (559:R)^2=1+2*559) (root : centerTwoCubic (559:R) x=0) (i : Fin 3) :
    let r:=archiveRawNormalizedR x (559:R) (2:R)
    let H:=semRead (f.comp orientedBase) x actualH2
    let B:=H*r 2
    let N:=481*x^2*orientedWeightedW f x
    IsUnit (centerTwoBareBracket x (literalClearedTerminalDeck x 559 B N) i) := by
  let r:=archiveRawNormalizedR x (559:R) (2:R)
  let H:=semRead (f.comp orientedBase) x actualH2
  let B:=H*r 2
  let N:=481*x^2*orientedWeightedW f x
  let y:=IntegerPolyRootReplay.eval ell x
  have paid:=read_checked_literal_clock f x root inv_cube_check
  change IntegerPolyRootReplay.eval invCube x*(y*y*y)=IntegerPolyRootReplay.eval [1] x at paid
  have unit : IsUnit (y*y*y) :=
    isUnit_iff_exists_inv'.mpr ⟨IntegerPolyRootReplay.eval invCube x,by
      simpa only [IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero] using paid⟩
  change IsUnit (centerTwoBareBracket x (literalClearedTerminalDeck x 559 B N) i)
  rw [literal_cleared_bare_read f x clean root i]
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp unit).1).1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
