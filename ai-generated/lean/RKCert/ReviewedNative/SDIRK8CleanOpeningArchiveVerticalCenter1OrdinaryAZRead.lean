module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OrdinaryNodalRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual ordinary A and doubled Z at center one. Each copied
bracket uses the same actual nodal read, and no row denominator
is inverted. The three-term minor will therefore carry a factor
4 from its two doubled Z positions. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair ordinaryA ordinaryZ omitThree)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneOrdinaryQExpr (p : Pair Expr) : Expr := centerOneMiddleX ⊠ p.z

def centerOneOrdinaryYExpr (p : Pair Expr) : Expr := p.z ⊟ p.x

def centerOneForwardExpr (n q : Expr) : Expr :=
  .coeff (-3360) (q ⊠ q ⊠ q) ⊞ .coeff 30 (n ⊠ q ⊠ q) ⊞
    .coeff 8343 (n ⊠ n ⊠ q) ⊟ .coeff 2226 (n ⊠ n ⊠ n)

def centerOneBEExpr (q y : Expr) (N : CenterNodal Expr) : Expr :=
  (.coeff (-44) q ⊞ .coeff 24 y) ⊠ N.main ⊞ .coeff 24 N.oCorrection ⊞
    (.coeff 24 q ⊟ .coeff 12 y) ⊠ N.eCorrection

def centerOneDoubleZEExpr (q y : Expr) (N : CenterNodal Expr) : Expr :=
  q ⊠ y ⊠ centerOneBEExpr q y N ⊞
    .coeff 4 (y ⊟ q) ⊠ (y ⊟ .coeff 2 q) ⊠ (y ⊟ .coeff 3 q) ⊠ N.main

def centerOneOrdinaryAExpr (p : Pair Expr) (N : CenterNodal Expr) : Expr :=
  let q:=centerOneOrdinaryQExpr p
  centerOneForwardExpr p.x q ⊠ centerOneBEExpr q (centerOneOrdinaryYExpr p) N

def centerOneOrdinaryDoubleZExpr (p : Pair Expr) (N : CenterNodal Expr) : Expr :=
  centerOneDoubleZEExpr (centerOneOrdinaryQExpr p) (centerOneOrdinaryYExpr p) N

variable {R : Type*} [CommRing R]

private theorem center_one_forward_literal (n q : R) :
    archiveForwardP (archiveCleanForwardNumerator (559:R)) n q=
      -3360*q^3+30*n*q^2+8343*n^2*q-2226*n^3 := by
  simp [archiveForwardP,archiveCleanForwardNumerator]
  ring

private theorem center_one_forward_read (g : R) (n q : Expr) :
    archiveForwardP (archiveCleanForwardNumerator (559:R)) (Packing.read g n) (Packing.read g q)=
      Packing.read g (centerOneForwardExpr n q) := by
  rw [center_one_forward_literal]
  simp only [centerOneForwardExpr,Packing.read,Int.cast_neg,Int.cast_ofNat]
  ring

private theorem center_one_BE_read (g : R) (q y : Expr) (N : CenterNodal Expr) :
    archiveCenterBE 1 (1:R) (Packing.read g q) (Packing.read g y) (readCenterOneNodal g N)=
      Packing.read g (centerOneBEExpr q y N) := by
  rw [center_one_BE]
  simp only [centerOneBEExpr,readCenterOneNodal,Packing.read,Int.cast_neg,Int.cast_ofNat]

private theorem center_one_double_ZE_read (g : R) (q y : Expr) (N : CenterNodal Expr) :
    2*archiveCenterZE 1 (1:R) (Packing.read g q) (Packing.read g y) (readCenterOneNodal g N)=
      Packing.read g (centerOneDoubleZEExpr q y N) := by
  rw [center_one_double_ZE,center_one_BE_read]
  simp only [centerOneDoubleZEExpr,readCenterOneNodal,Packing.read,Int.cast_ofNat]

/-- Read exactly the ordinary first entry and twice the ordinary ZE
value, without cancelling the factor 2 in any coefficient ring. -/
theorem center_one_ordinary_AZ_of_reads (g : R) (p : Fin 6→Pair R) (d : R) (i : Fin 3)
    (K : Pair Expr) (pairRead : ordinaryPair p i=readCenterOneOpeningPair g K)
    (N : CenterNodal Expr)
    (nodalRead : archiveCenterNodal 1 g (1:R) p d (omitThree i)=readCenterOneNodal g N) :
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d i=
      Packing.read g (centerOneOrdinaryAExpr K N) ∧
    2*ordinaryZ 1 g (1:R) p d i=Packing.read g (centerOneOrdinaryDoubleZExpr K N) := by
  let q:=g*(ordinaryPair p i).z
  let y:=(ordinaryPair p i).z-(ordinaryPair p i).x
  have px : (ordinaryPair p i).x=Packing.read g K.x := congrArg Pair.x pairRead
  have pz : (ordinaryPair p i).z=Packing.read g K.z := congrArg Pair.z pairRead
  have x : Packing.read g centerOneMiddleX=g := by
    simp [centerOneMiddleX,Packing.read,IntegerPolyRootReplay.eval]
  have qRead : q=Packing.read g (centerOneOrdinaryQExpr K) := by
    change g*(ordinaryPair p i).z=_
    rw [pz]
    simp only [centerOneOrdinaryQExpr,Packing.read,x]
  have yRead : y=Packing.read g (centerOneOrdinaryYExpr K) := by
    change (ordinaryPair p i).z-(ordinaryPair p i).x=Packing.read g K.z-Packing.read g K.x
    rw [pz,px]
  constructor
  · change archiveForwardP (archiveCleanForwardNumerator (559:R)) (ordinaryPair p i).x q*
      archiveCenterBE 1 (1:R) q y (archiveCenterNodal 1 g (1:R) p d (omitThree i))=
      Packing.read g (centerOneForwardExpr K.x (centerOneOrdinaryQExpr K))*
      Packing.read g (centerOneBEExpr (centerOneOrdinaryQExpr K) (centerOneOrdinaryYExpr K) N)
    rw [qRead,yRead,px,nodalRead,center_one_forward_read,center_one_BE_read]
  · change 2*archiveCenterZE 1 (1:R) q y (archiveCenterNodal 1 g (1:R) p d (omitThree i))=
      Packing.read g (centerOneDoubleZEExpr (centerOneOrdinaryQExpr K) (centerOneOrdinaryYExpr K) N)
    rw [qRead,yRead,nodalRead,center_one_double_ZE_read]

def centerOneOrdinaryNodalOfColumnsExpr (C : Fin 4→Fin 3→ZP) (S : Fin 3→Expr)
    (i : Fin 3) : CenterNodal Expr :=
  let E:=centerOneCompactRawThree C
  centerOneOrdinaryNodalExpr (centerOneOrdinaryOpeningPairs E) S (E 0) (centerOneOrdinaryDefectExpr E) i

theorem actual_center_one_ordinary_AZ_of_suffix_reads (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (S : Fin 3→Expr)
    (suffixRead : CenterOneSuffixReads g (archiveRawReducedDeck g (559:R) (1:R)) S)
    (i : Fin 3) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    let K:=centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C) i
    let N:=centerOneOrdinaryNodalOfColumnsExpr C S i
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d i=
      Packing.read g (centerOneOrdinaryAExpr K N) ∧
    2*ordinaryZ 1 g (1:R) p d i=Packing.read g (centerOneOrdinaryDoubleZExpr K N) :=
  center_one_ordinary_AZ_of_reads g (archiveRawReducedDeck g (559:R) (1:R))
    (-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2) i
    (centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C) i)
    (actual_center_one_opening_pairs_of_fit g C fit i) (centerOneOrdinaryNodalOfColumnsExpr C S i)
    (actual_center_one_ordinary_nodal_of_suffix_reads g C fit S suffixRead i)

theorem actual_center_one_ordinary_AZ_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (i : Fin 3) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    let d:=-g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g (559:R) (1:R) 2
    let K:=centerOneOrdinaryOpeningPairs (centerOneCompactRawThree C) i
    let N:=centerOneOrdinaryNodalOfColumnsExpr C (centerOneSuffixProducts C (centerOneCompactRawThree C)) i
    ordinaryA 1 g (1:R) (archiveCleanForwardNumerator (559:R)) p d i=
      Packing.read g (centerOneOrdinaryAExpr K N) ∧
    2*ordinaryZ 1 g (1:R) p d i=Packing.read g (centerOneOrdinaryDoubleZExpr K N) :=
  actual_center_one_ordinary_AZ_of_suffix_reads g C fit
    (centerOneSuffixProducts C (centerOneCompactRawThree C))
    (actual_center_one_suffix_products_of_fit g C fit) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
