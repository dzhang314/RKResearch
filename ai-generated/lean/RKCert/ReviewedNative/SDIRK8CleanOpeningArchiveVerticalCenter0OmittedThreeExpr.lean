module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the actual omitted-row-three center-zero minor in three
signed terms from six specified actual row reads. This reader neither
computes nor asserts any of the six residue matches. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0 NormalizedTable
open VerticalCenter2Suffix
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerZeroWedgeExpr (i j : Fin 3) : Expr :=
  let a:=centerZeroOrdinaryPair i
  let b:=centerZeroOrdinaryPair j
  a.x⊠b.z ⊟ a.z⊠b.x

def centerZeroOmittedThreeExpr (a z : Fin 3→ZP) : Expr :=
  .coeff ((2238:ℤ)^2) (centerZeroX⊠
    ((.atom (a 0)⊠.atom (z 1)⊠.atom (z 2)⊠centerZeroWedgeExpr 1 2) ⊟
      (.atom (a 1)⊠.atom (z 0)⊠.atom (z 2)⊠centerZeroWedgeExpr 0 2) ⊞
      (.atom (a 2)⊠.atom (z 0)⊠.atom (z 1)⊠centerZeroWedgeExpr 0 1)))

variable {S : Type*} [CommRing S]

private theorem read_center_zero_wedge (f : PointField→+*S) (g : S) (i j : Fin 3) :
    let p:=archiveRawReducedDeck g (559:S) 0
    clockWedge (ordinaryPair p i) (ordinaryPair p j)=Packing.read g (centerZeroWedgeExpr i j) := by
  dsimp only
  rw [actual_center_zero_ordinary_pair_expr f g i,actual_center_zero_ordinary_pair_expr f g j]
  rfl

/-- No new calculations or root assumptions enter this structural
join. Its hypotheses are exactly the actual rows for the fixed section. -/
theorem actual_center_zero_omitted_three_expr (f : PointField→+*S) (g : S) (a z : Fin 3→ZP)
    (fitA : let p:=archiveRawReducedDeck g (559:S) 0
            let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
            ∀i,ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:S)) p d i=eval (a i) g)
    (fitZ : let p:=archiveRawReducedDeck g (559:S) 0
            let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
            ∀i,ordinaryZ 0 g 0 p d i=eval (z i) g) :
    archiveCenterMinor (0:Fin 3) g (559:S) 0 ((3:Fin 4).succAbove)=
      Packing.read g (centerZeroOmittedThreeExpr a z) := by
  let p:=archiveRawReducedDeck g (559:S) (0:S)
  let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
  have A (i : Fin 3) : ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:S)) p d i=eval (a i) g :=
    fitA i
  have Z (i : Fin 3) : ordinaryZ 0 g 0 p d i=eval (z i) g := fitZ i
  have W (i j : Fin 3) :
      clockWedge (ordinaryPair p i) (ordinaryPair p j)=Packing.read g (centerZeroWedgeExpr i j) :=
    read_center_zero_wedge f g i j
  rw [actual_omit_three_factor]
  change ordinaryDet (2+4*(559:S)) g
    (ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:S)) p d)
    (ordinaryZ 0 g 0 p d) (ordinaryPair p)=_
  simp only [ordinaryDet,A,Z,W,centerZeroOmittedThreeExpr,Packing.read,center_zero_X_read,Int.cast_pow,Int.cast_ofNat]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
