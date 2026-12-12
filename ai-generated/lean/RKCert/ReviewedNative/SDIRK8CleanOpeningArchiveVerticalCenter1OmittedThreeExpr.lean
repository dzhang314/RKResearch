module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OpeningDeckRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual omitted-row-three center-one minor has two ZE
positions in each signed determinant term. Read all six ordinary
rows with doubled Z, retaining the common factor 4 over any ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair ordinaryA ordinaryZ clockWedge ordinaryDet actual_omit_three_factor)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneOmittedWedgeExpr (P : Fin 3→Pair Expr) (i j : Fin 3) : Expr :=
  let a:=P i
  let b:=P j
  a.x ⊠ b.z ⊟ a.z ⊠ b.x

def centerOneOmittedThreeExpr (P : Fin 3→Pair Expr) (A D : Fin 3→Expr) : Expr :=
  .coeff ((2238:ℤ)^2) (centerOneMiddleX ⊠
    ((A 0 ⊠ D 1 ⊠ D 2 ⊠ centerOneOmittedWedgeExpr P 1 2) ⊟
      (A 1 ⊠ D 0 ⊠ D 2 ⊠ centerOneOmittedWedgeExpr P 0 2) ⊞
      (A 2 ⊠ D 0 ⊠ D 1 ⊠ centerOneOmittedWedgeExpr P 0 1)))

variable {R : Type*} [CommRing R]

abbrev CenterOneOmittedAFits (g : R) (A : Fin 3→Expr) : Prop :=
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
  ∀i,ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d i=Packing.read g (A i)

abbrev CenterOneOmittedDoubleZFits (g : R) (D : Fin 3→Expr) : Prop :=
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
  ∀i,2*ordinaryZ 1 g (1:R) p d i=Packing.read g (D i)

private theorem ordinary_det_double_z (ε g : R) (A Z : Fin 3→R) (P : Fin 3→Pair R) :
    4*ordinaryDet ε g A Z P=ordinaryDet ε g A (fun i=>2*Z i) P := by
  unfold ordinaryDet
  ring

private theorem read_center_one_omitted_wedge (g : R) (p : Fin 6→Pair R)
    (P : Fin 3→Pair Expr) (openRead : CenterOneOpeningPairFits g p P) (i j : Fin 3) :
    clockWedge (ordinaryPair p i) (ordinaryPair p j)=Packing.read g (centerOneOmittedWedgeExpr P i j) := by
  simp only [openRead i,openRead j,clockWedge,readCenterOneOpeningPair,centerOneOmittedWedgeExpr,Packing.read]

/-- Use the stock omission of row 3 and the stock actual deck, with
its fifth denominator unchanged inside each ordinary nodal read.
The two independent row-read families determine the three terms. -/
theorem actual_center_one_omitted_three_scaled_of_reads (g : R) (P : Fin 3→Pair Expr)
    (openRead : CenterOneOpeningPairFits g (archiveRawReducedDeck g (559:R) (1:R)) P)
    (A D : Fin 3→Expr) (fitA : CenterOneOmittedAFits g A) (fitD : CenterOneOmittedDoubleZFits g D) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      Packing.read g (centerOneOmittedThreeExpr P A D) := by
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
  have a (i : Fin 3) :
      ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d i=Packing.read g (A i) :=
    fitA i
  have dd (i : Fin 3) : 2*ordinaryZ 1 g (1:R) p d i=Packing.read g (D i) := fitD i
  have w (i j : Fin 3) :
      clockWedge (ordinaryPair p i) (ordinaryPair p j)=Packing.read g (centerOneOmittedWedgeExpr P i j) :=
    read_center_one_omitted_wedge g p P openRead i j
  have x : Packing.read g centerOneMiddleX=g := by
    simp [centerOneMiddleX,Packing.read,IntegerPolyRootReplay.eval]
  rw [actual_omit_three_factor]
  change 4*ordinaryDet (2+4*(559:R)) g
    (ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d)
    (ordinaryZ 1 g (1:R) p d) (ordinaryPair p)=_
  rw [ordinary_det_double_z]
  simp only [ordinaryDet,a,dd,w,centerOneOmittedThreeExpr,Packing.read,x,Int.cast_pow,Int.cast_ofNat]
  ring

theorem actual_center_one_omitted_three_scaled_of_fits (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (A D : Fin 3→Expr)
    (fitA : CenterOneOmittedAFits g A) (fitD : CenterOneOmittedDoubleZFits g D) :
    4*archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=
      Packing.read g (centerOneOmittedThreeExpr
        (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C)) A D) :=
  actual_center_one_omitted_three_scaled_of_reads g
    (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C))
    (actual_center_one_opening_pairs_of_fit g C fit) A D fitA fitD

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
