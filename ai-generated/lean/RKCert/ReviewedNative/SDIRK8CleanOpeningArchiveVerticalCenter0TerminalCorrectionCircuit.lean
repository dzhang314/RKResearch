module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalScaleBCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalBareWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The signed cubic fourth-pair correction is a six-tap
polynomial circuit. These are coefficient formulas, not a
finite check or an evaluated projected determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot IntegralWord
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Peel (centerZeroFourthCubicStencil)
open VerticalCenter0Deck
open VerticalCenter2Projected (skew)
open VerticalCenter0Model (centerZeroCubic)
open NormalizedTable (PointField)
open VerticalCenter0MomentModel (momentPower read_momentPower)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def correctionHopExpr (i : Fin 4) : Expr :=
  .atom [-4*(mass (i.val+5):ℤ),8*(mass (i.val+4):ℤ),-4*(mass (i.val+3):ℤ)]

def correctionStencilExpr (i : Fin 4) : Expr :=
  .atom [0,4*(mass (i.val+4):ℤ),-10*(mass (i.val+3):ℤ),8*(mass (i.val+2):ℤ),-2*(mass (i.val+1):ℤ)]

def correctionKernelExpr (i j : Fin 4) : Expr :=
  momentPower (5-i.val-j.val) ⊠
    (.coeff (J (1:ℤ) (559:ℤ) i j) terminalR2 ⊟ .coeff (W (1:ℤ) (559:ℤ) i j) terminalR3)

def terminalCorrectionExpr : Expr :=
  let tap (i j : Fin 4) :=
    correctionKernelExpr i j ⊠
      (correctionHopExpr i ⊠ correctionStencilExpr j ⊟ correctionHopExpr j ⊠ correctionStencilExpr i)
  tap 0 1 ⊞ tap 0 2 ⊞ tap 0 3 ⊞ tap 1 2 ⊞ tap 1 3 ⊞ tap 2 3

private theorem literal_J_degree (x u : R) (i j : Fin 4) :
    J x u i j=x^(5-i.val-j.val)*J 1 u i j := by
  fin_cases i <;> fin_cases j <;>
    simp [J,view,wedge,scaleKernel,baseHop,reducedClock] <;> ring

private theorem literal_W_degree (x u : R) (i j : Fin 4) :
    W x u i j=x^(5-i.val-j.val)*W 1 u i j := by
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,rearHop,rearHead,a0,a1,a2] <;> ring

private theorem cast_literal_J (i j : Fin 4) :
    ((J (1:ℤ) (559:ℤ) i j:ℤ):R)=J (1:R) (559:R) i j := by
  let f:=Int.castRingHom R
  have e:=congrFun (congrFun (J_map f 1 559) i) j
  change f (J 1 559 i j)=J (f 1) (f 559) i j at e
  rw [map_one,map_ofNat] at e
  exact e

private theorem cast_literal_W (i j : Fin 4) :
    ((W (1:ℤ) (559:ℤ) i j:ℤ):R)=W (1:R) (559:R) i j := by
  let f:=Int.castRingHom R
  have e:=congrFun (congrFun (W_map f 1 559) i) j
  change f (W 1 559 i j)=W (f 1) (f 559) i j at e
  rw [map_one,map_ofNat] at e
  exact e

private theorem read_correction_kernel (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) (i j : Fin 4) :
    let r:=archiveRawNormalizedR x (559:R) 0
    Packing.read x (correctionKernelExpr i j)=reducedFrontWedge x (559:R) ![r 2,r 3,0,0] i j := by
  let r:=archiveRawNormalizedR x (559:R) 0
  simp only [correctionKernelExpr,Packing.read,read_momentPower,read_terminal_R2 f x root,
    read_terminal_R3 f x root,cast_literal_J,cast_literal_W]
  change x^(5-i.val-j.val)*(J 1 (559:R) i j*r 2-W 1 (559:R) i j*r 3)=
    r 2*J x (559:R) i j-r 3*W x (559:R) i j
  rw [literal_J_degree x (559:R) i j,literal_W_degree x (559:R) i j]
  ring

private theorem word_basis_hop_entry (x : R) (i j : Fin 4) :
    wordBasis x [none] i j=(mass (i.val+j.val+2):R)-x*(mass (i.val+j.val+1):R) := by
  change (mass (i.val+1+j.val+1):R)-x*(mass (i.val+j.val+1):R)=_
  rw [show i.val+1+j.val+1=i.val+j.val+2 by omega]

private theorem read_correction_hop (x : R) (i : Fin 4) :
    Packing.read x (correctionHopExpr i)=push (wordBasis x [none]) (rearHop x 0) i := by
  rw [zero_hop_vector]
  simp [correctionHopExpr,Packing.read,IntegerPolyRootReplay.eval,push,dotFour,word_basis_hop_entry]
  ring

private theorem read_correction_stencil (x : R) (i : Fin 4) :
    Packing.read x (correctionStencilExpr i)=centerZeroFourthCubicStencil x 0 (wordBasis x [none]) i := by
  simp [correctionStencilExpr,Packing.read,IntegerPolyRootReplay.eval,centerZeroFourthCubicStencil,word_basis_hop_entry]
  ring

theorem read_center_zero_terminal_correction (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    let r:=archiveRawNormalizedR x (559:R) 0
    Packing.read x terminalCorrectionExpr=centerZeroFourthCorrection x (559:R) 0 (r 2) (r 3) := by
  simp only [terminalCorrectionExpr,Packing.read,read_correction_kernel f x root,
    read_correction_hop,read_correction_stencil,centerZeroFourthCorrection,skew,ExteriorPencil.contract,wedge]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
