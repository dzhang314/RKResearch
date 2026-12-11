module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2WordExpr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the actual omitted-three incidence using once-only hop,
rear-BE, and rear-ZE residues. The unnormalized center-two
brackets retain all scales and require no subtraction by a unit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
open SmallProjectiveCubicCut
open NormalizedTable VerticalCenter2Suffix ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

abbrev centerDeck {S : Type*} [CommRing S] (g : S) : Fin 6→Pair S :=
  archiveRawReducedDeck g (559:S) (2:S)

abbrev centerDefect {S : Type*} [CommRing S] (g : S) : S :=
  -g*verticalRest (2:Fin 3) (2:S)*archiveRawNormalizedR g (559:S) (2:S) 2

private theorem actual_rear_denom {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) :
    (centerDeck g 5).z=Packing.read g R0Expr := actual_raw_R0_read f g

def defectE : Expr := .coeff (-8) (xExpr ⊠ R2Expr)

private theorem actual_defectE {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) :
    centerDefect g=Packing.read g defectE := by
  unfold centerDefect
  rw [show verticalRest (2:Fin 3) (2:S)=8 by norm_num [verticalRest],actual_raw_R2_read f]
  simp [defectE,R2Expr,Packing.read,read_xExpr]
  ring

def qExpr (i : Fin 3) : Expr := xExpr ⊠ (pairExpr i).z
def yExpr (i : Fin 3) : Expr := (pairExpr i).z ⊟ (pairExpr i).x

def nodalExpr (i : Fin 3) (hop : Expr) : CenterNodal Expr :=
  ⟨R0Expr ⊠ hop,
    .coeff (-1) (R0Expr ⊠ wordExpr i shiftTerm) ⊟ defectE ⊠ wordExpr i headTerm,
    .coeff (-1) ((pairExpr i).z ⊠ defectE ⊠ hop)⟩

def readNodal {S : Type*} [CommRing S] (g : S) (n : CenterNodal Expr) : CenterNodal S :=
  ⟨Packing.read g n.main,Packing.read g n.eCorrection,Packing.read g n.oCorrection⟩

theorem actual_nodal_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0)
    (i : Fin 3) (hop : Expr)
    (hHop : finishWord (centerDeck g) i (readSuffix g (centerDeck g) (signedArchiveFlow g (2:S) [none]))=
      Packing.read g hop) :
    archiveCenterNodal (2:Fin 3) g (2:S) (centerDeck g) (centerDefect g) (omitThree i)=
      readNodal g (nodalExpr i hop) := by
  have hH:=actual_word_expr f g root i (signedArchiveFlow g (2:S) []) headTerm
    (fun k hk=>head_term_read g k (by omega))
  have hJ:=actual_word_expr f g root i (moment (verticalShiftQuot g (2:S) 2)) shiftTerm
    (fun k _=>shift_term_read g k)
  rw [ordinary_nodal_suffix,hHop,hH,hJ,actual_rear_denom f,actual_defectE f,actual_pair_expr f g i]
  simp [readNodal,nodalExpr,readPair,Packing.read]

theorem center_two_BE {S : Type*} [CommRing S] (q y : S) (n : CenterNodal S) :
    archiveCenterBE 2 (2:S) q y n=
      n.main*(-108*q+92*y)+48*n.oCorrection+48*(q-y)*n.eCorrection := by
  simp [archiveCenterBE,verticalBEQuot,archiveDividedBE,archiveBeta,archiveFeed,
    archiveRearD,archiveSignedCoefficients]
  ring

theorem center_two_ZE {S : Type*} [CommRing S] (q y : S) (n : CenterNodal S) :
    archiveCenterZE 2 (2:S) q y n=
      q^2*archiveCenterBE 2 (2:S) q y n+4*n.main*(q-y)*(5*q-y)*(3*q-y) := by
  rw [center_two_BE]
  simp [archiveCenterZE,verticalZEQuot,archiveDividedZE,archiveRearT,archiveRearPWithoutBeta,
    archiveSignedCoefficients,archiveFeed,archiveBeta]
  ring

def beExpr (i : Fin 3) (hop : Expr) : Expr :=
  let n:=nodalExpr i hop
  let q:=qExpr i
  let y:=yExpr i
  (n.main ⊠ (.coeff (-108) q ⊞ .coeff 92 y)) ⊞ .coeff 48 n.oCorrection ⊞
    .coeff 48 ((q ⊟ y) ⊠ n.eCorrection)

def zeExpr (i : Fin 3) (hop be : Expr) : Expr :=
  let q:=qExpr i
  let y:=yExpr i
  (q ⊠ q ⊠ be) ⊞
    .coeff 4 ((R0Expr ⊠ hop) ⊠ (q ⊟ y) ⊠ (.coeff 5 q ⊟ y) ⊠ (.coeff 3 q ⊟ y))

abbrev centerBE {S : Type*} [CommRing S] (g : S) (i : Fin 3) : S :=
  let x:=ordinaryPair (centerDeck g) i
  archiveCenterBE 2 (2:S) (g*x.z) (x.z-x.x)
    (archiveCenterNodal 2 g (2:S) (centerDeck g) (centerDefect g) (omitThree i))

theorem actual_be_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0)
    (i : Fin 3) (hop : Expr)
    (hHop : finishWord (centerDeck g) i (readSuffix g (centerDeck g) (signedArchiveFlow g (2:S) [none]))=
      Packing.read g hop) :
    centerBE g i=Packing.read g (beExpr i hop) := by
  unfold centerBE
  rw [center_two_BE,actual_nodal_expr f g root i hop hHop,actual_pair_expr f g i]
  simp [beExpr,qExpr,yExpr,readPair,readNodal,Packing.read,read_xExpr]
  ring

theorem actual_ze_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0)
    (i : Fin 3) (hop be : Expr)
    (hHop : finishWord (centerDeck g) i (readSuffix g (centerDeck g) (signedArchiveFlow g (2:S) [none]))=
      Packing.read g hop)
    (hBE : centerBE g i=Packing.read g be) :
    ordinaryZ (2:Fin 3) g (2:S) (centerDeck g) (centerDefect g) i=
      Packing.read g (zeExpr i hop be) := by
  unfold ordinaryZ
  rw [center_two_ZE]
  change _*centerBE g i+_ = _
  rw [hBE,actual_nodal_expr f g root i hop hHop,actual_pair_expr f g i]
  simp [zeExpr,qExpr,yExpr,nodalExpr,readPair,readNodal,Packing.read,read_xExpr,pow_two]
  ring

def aExpr (i : Fin 3) (be : Expr) : Expr :=
  let n:=(pairExpr i).x
  let q:=qExpr i
  (.coeff (-3360) (q ⊠ q ⊠ q) ⊞ .coeff 30 (n ⊠ q ⊠ q) ⊞
    .coeff 8343 (n ⊠ n ⊠ q) ⊟ .coeff 2226 (n ⊠ n ⊠ n)) ⊠ be

private theorem center_forward {S : Type*} [CommRing S] (n q : S) :
    archiveForwardP (archiveCleanForwardNumerator (559:S)) n q=
      -3360*q^3+30*n*q^2+8343*n^2*q-2226*n^3 := by
  simp [archiveForwardP,archiveCleanForwardNumerator]
  ring

theorem actual_a_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) (i : Fin 3) (be : Expr)
    (hBE : centerBE g i=Packing.read g be) :
    ordinaryA (2:Fin 3) g (2:S) (archiveCleanForwardNumerator (559:S)) (centerDeck g)
      (centerDefect g) i=Packing.read g (aExpr i be) := by
  dsimp only [ordinaryA]
  rw [center_forward]
  change _*centerBE g i=_
  rw [hBE,actual_pair_expr f g i]
  simp [aExpr,qExpr,readPair,Packing.read,read_xExpr]
  ring

def wedgeExpr (i j : Fin 3) : Expr :=
  (pairExpr i).x ⊠ (pairExpr j).z ⊟ (pairExpr i).z ⊠ (pairExpr j).x

def minorExpr (A Z : Fin 3→Expr) : Expr :=
  .coeff (2238^2) (xExpr ⊠
    (A 0 ⊠ Z 1 ⊠ Z 2 ⊠ wedgeExpr 1 2 ⊟
     A 1 ⊠ Z 0 ⊠ Z 2 ⊠ wedgeExpr 0 2 ⊞ A 2 ⊠ Z 0 ⊠ Z 1 ⊠ wedgeExpr 0 1))

theorem actual_minor_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (A Z : Fin 3→Expr)
    (hA : ∀i,ordinaryA (2:Fin 3) g (2:S) (archiveCleanForwardNumerator (559:S)) (centerDeck g)
      (centerDefect g) i=Packing.read g (A i))
    (hZ : ∀i,ordinaryZ (2:Fin 3) g (2:S) (centerDeck g) (centerDefect g) i=Packing.read g (Z i)) :
    archiveCenterMinor (2:Fin 3) g (559:S) (2:S) ((3:Fin 4).succAbove)=
      Packing.read g (minorExpr A Z) := by
  rw [actual_omit_three_factor]
  dsimp only [ordinaryDet]
  rw [hA 0,hA 1,hA 2,hZ 0,hZ 1,hZ 2,
    actual_pair_expr f g 0,actual_pair_expr f g 1,actual_pair_expr f g 2]
  simp [minorExpr,wedgeExpr,clockWedge,readPair,Packing.read,read_xExpr]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
