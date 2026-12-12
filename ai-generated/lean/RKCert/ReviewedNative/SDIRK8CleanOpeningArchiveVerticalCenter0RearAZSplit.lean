module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0OrdinaryAZExpr
import Mathlib.Tactic.Ring

@[expose] public section

/-! Split the two actual rear ordinary reads through a shared BE
checkpoint and through the principal hop term. A separate fit of the
rear-pair numerator keeps the large integral rear guard out of cubic
packing checks. No numerical candidate is defined or checked here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerZeroRearPrincipalExpr : Expr :=
  centerZeroR 0 ⊠ centerZeroWordExpr 2 row0Hop

def centerZeroRearAWith (n be : ZP) : Expr :=
  centerZeroForwardExpr (.atom n) (centerZeroQExpr 2) ⊠ .atom be

def centerZeroRearZWith (n be principal : ZP) : Expr :=
  let y:=(centerZeroOrdinaryPair 2).z ⊟ .atom n
  let w:=centerZeroQExpr 2 ⊟ y
  y⊠y⊠.atom be ⊞ .coeff 12 (w⊠w⊠w⊠.atom principal)

variable {S : Type*} [CommRing S]

theorem read_center_zero_row2_Z_split (g : S) :
    Packing.read g (centerZeroZExpr 2)=
      Packing.read g (centerZeroYExpr 2)*Packing.read g (centerZeroYExpr 2)*
        Packing.read g (centerZeroBEExpr 2)+
      12*(Packing.read g (centerZeroQExpr 2)-Packing.read g (centerZeroYExpr 2))^3*
        Packing.read g centerZeroRearPrincipalExpr := by
  simp only [centerZeroZExpr,centerZeroBEExpr,centerZeroRearPrincipalExpr,Packing.read,Int.cast_ofNat]
  ring

theorem read_center_zero_row2_A_from_cuts (g : S) (n be : ZP)
    (hn : Packing.read g (centerZeroOrdinaryPair 2).x=eval n g)
    (hb : Packing.read g (centerZeroBEExpr 2)=eval be g) :
    Packing.read g (centerZeroAExpr 2)=Packing.read g (centerZeroRearAWith n be) := by
  have hp : Packing.read g (centerZeroForwardExpr (centerZeroOrdinaryPair 2).x (centerZeroQExpr 2))=
      Packing.read g (centerZeroForwardExpr (.atom n) (centerZeroQExpr 2)) := by
    simp only [centerZeroForwardExpr,Packing.read,hn]
  change Packing.read g (centerZeroForwardExpr (centerZeroOrdinaryPair 2).x (centerZeroQExpr 2))*
      Packing.read g (centerZeroBEExpr 2)=
    Packing.read g (centerZeroForwardExpr (.atom n) (centerZeroQExpr 2))*eval be g
  rw [hp,hb]

theorem read_center_zero_row2_Z_from_cuts (g : S) (n be principal : ZP)
    (hn : Packing.read g (centerZeroOrdinaryPair 2).x=eval n g)
    (hb : Packing.read g (centerZeroBEExpr 2)=eval be g)
    (ht : Packing.read g centerZeroRearPrincipalExpr=eval principal g) :
    Packing.read g (centerZeroZExpr 2)=Packing.read g (centerZeroRearZWith n be principal) := by
  rw [read_center_zero_row2_Z_split]
  have hy : Packing.read g (centerZeroYExpr 2)=
      Packing.read g (centerZeroOrdinaryPair 2).z-eval n g := by
    change Packing.read g (centerZeroOrdinaryPair 2).z-Packing.read g (centerZeroOrdinaryPair 2).x=_
    rw [hn]
  simp only [hy,hb,ht,centerZeroRearZWith,Packing.read,Int.cast_ofNat]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
