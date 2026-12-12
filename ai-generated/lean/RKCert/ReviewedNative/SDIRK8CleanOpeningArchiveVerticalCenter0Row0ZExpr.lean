module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ZProdSuffix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CrossSuffix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0XProdSuffix
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixProducts
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first ordinary Z entry at the literal center-zero section.
The three signed words reuse the three audited suffix residues.
Only the symbolic read is supplied; no row remainder is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 NormalizedTable
open VerticalCenter2Suffix VerticalCenter0Record
open VerticalCenter2Coefficients (read_suffix_products)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def row0SuffixExpr (t : ℕ→Expr) (j : ℕ) : Expr :=
  .coeff ((((j+1)*(j+2)):ℕ):ℤ) (.atom centerZeroZProdRemainder ⊠ t (j+2)) ⊟
    .coeff ((j+1:ℕ):ℤ) (.atom centerZeroCrossRemainder ⊠ t (j+1)) ⊞
    .atom centerZeroXProdRemainder ⊠ t j

def row0WordExpr (t : ℕ→Expr) : Expr :=
  let a:=centerZeroOrdinaryPair 1
  let b:=centerZeroOrdinaryPair 2
  .coeff 2 (a.z⊠b.z⊠row0SuffixExpr t 2) ⊟
    (a.z⊠b.x⊞a.x⊠b.z)⊠row0SuffixExpr t 1 ⊞ a.x⊠b.x⊠row0SuffixExpr t 0

def row0Head (j : ℕ) : Expr := .atom [-(4:ℤ)*(mass (j+3):ℤ)]

def row0Hop (j : ℕ) : Expr :=
  .atom [-(4:ℤ)*(mass (j+4):ℤ),(4:ℤ)*(mass (j+3):ℤ)]

def row0Shift (j : ℕ) : Expr :=
  .atom [0,-(4:ℤ)*(mass (j+3):ℤ),(6:ℤ)*(mass (j+2):ℤ),-(2:ℤ)*(mass (j+1):ℤ)]

def row0ZExpr : Expr :=
  let R:=centerZeroR 0
  let d:=centerZeroDefect
  let q:=centerZeroX
  let y:=centerZeroOne ⊟ .coeff 560 centerZeroX
  let b:=.coeff (-24) q ⊞ .coeff 12 y
  let c:=.coeff 12 q ⊟ .coeff 4 y
  let w:=q⊟y
  ((y⊠y⊠(b⊠R ⊞ .coeff 12 d)) ⊞ .coeff 12 (w⊠w⊠w⊠R)) ⊠ row0WordExpr row0Hop ⊞
    (y⊠y⊠c) ⊠ (R⊠row0WordExpr row0Shift ⊞ d⊠row0WordExpr row0Head)

variable {S : Type*} [CommRing S]

private theorem read_row0_head (g : S) (j : ℕ) (h : j≤4) :
    signedArchiveFlow g (0:S) [] j=Packing.read g (row0Head j) := by
  rw [center_zero_head g j (by omega)]
  simp [row0Head,Packing.read,IntegerPolyRootReplay.eval]

private theorem read_row0_hop (g : S) (j : ℕ) (h : j≤4) :
    signedArchiveFlow g (0:S) [none] j=Packing.read g (row0Hop j) := by
  rw [center_zero_hop g j h]
  simp [row0Hop,Packing.read,IntegerPolyRootReplay.eval]
  ring

private theorem read_row0_shift (g : S) (j : ℕ) :
    moment (verticalShiftQuot g (0:S) 0) j=Packing.read g (row0Shift j) := by
  rw [center_zero_shift]
  simp [row0Shift,Packing.read,IntegerPolyRootReplay.eval]
  ring

private theorem read_row0_word (f : PointField→+*S) (g : S) (root : eval monicComplement g=0)
    (t : ℕ→S) (e : ℕ→Expr) (read_t : ∀j≤4,t j=Packing.read g (e j)) :
    let p:=archiveRawReducedDeck g (559:S) 0
    finishWord p 0 (readSuffix g p t)=Packing.read g (row0WordExpr e) := by
  let p:=archiveRawReducedDeck g (559:S) (0:S)
  have a : p 1=readCenterZeroPair g (centerZeroOrdinaryPair 1) :=
    actual_center_zero_ordinary_pair_expr f g (1:Fin 3)
  have b : p 2=readCenterZeroPair g (centerZeroOrdinaryPair 2) :=
    actual_center_zero_ordinary_pair_expr f g (2:Fin 3)
  have z : (p 3).z*(p 4).z=eval centerZeroZProdRemainder g :=
    actual_center_zero_z_suffix_remainder f g root
  have m : (p 3).z*(p 4).x+(p 3).x*(p 4).z=eval centerZeroCrossRemainder g :=
    actual_center_zero_cross_suffix_remainder f g root
  have x : (p 3).x*(p 4).x=eval centerZeroXProdRemainder g :=
    actual_center_zero_x_suffix_remainder f g root
  have step (j : ℕ) (hj : j≤2) : readSuffix g p t j=Packing.read g (row0SuffixExpr e j) := by
    rw [read_suffix_products,z,m,x,read_t (j+2) (by omega),read_t (j+1) (by omega),read_t j (by omega)]
    simp only [row0SuffixExpr,Packing.read,Int.cast_natCast,Nat.cast_mul,Int.cast_mul]
    ring
  change twoMarks (p 1) (p 2) (readSuffix g p t)=Packing.read g (row0WordExpr e)
  rw [a,b]
  unfold twoMarks
  rw [step 0 (by decide),step 1 (by decide),step 2 (by decide)]
  simp only [row0WordExpr,readCenterZeroPair,Packing.read,Int.cast_ofNat]
  ring

/-- The exact center-zero ordinary Z row at i=0, evaluated
from the signed slit expressions under only the h₀-root hypothesis. -/
theorem actual_center_zero_row0_Z_expr (f : PointField→+*S) (g : S)
    (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:S) 0
    let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
    ordinaryZ 0 g 0 p d 0=Packing.read g row0ZExpr := by
  let p:=archiveRawReducedDeck g (559:S) (0:S)
  let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
  change ordinaryZ 0 g 0 p d 0=_
  have pa : ordinaryPair p 0=readCenterZeroPair g (centerZeroOrdinaryPair 0) :=
    actual_center_zero_ordinary_pair_expr f g (0:Fin 3)
  have pz : (ordinaryPair p 0).z=1 := by
    rw [pa]
    change Packing.read g centerZeroOne=1
    simp [centerZeroOne,Packing.read,IntegerPolyRootReplay.eval]
  have px : (ordinaryPair p 0).x=560*g := by
    rw [pa]
    change Packing.read g (.coeff 560 centerZeroX)=560*g
    simp only [Packing.read,center_zero_X_read,Int.cast_ofNat]
  have p5 : (p 5).z=Packing.read g (centerZeroR 0) :=
    (actual_center_zero_fifth_z_defect_exprs f g).1
  have hd : d=Packing.read g centerZeroDefect :=
    (actual_center_zero_fifth_z_defect_exprs f g).2
  have e : finishWord p 0 (readSuffix g p (signedArchiveFlow g (0:S) []))=
      Packing.read g (row0WordExpr row0Head) :=
    read_row0_word f g root (signedArchiveFlow g (0:S) []) row0Head (read_row0_head g)
  have h : finishWord p 0 (readSuffix g p (signedArchiveFlow g (0:S) [none]))=
      Packing.read g (row0WordExpr row0Hop) :=
    read_row0_word f g root (signedArchiveFlow g (0:S) [none]) row0Hop (read_row0_hop g)
  have j : finishWord p 0 (readSuffix g p (moment (verticalShiftQuot g (0:S) 0)))=
      Packing.read g (row0WordExpr row0Shift) :=
    read_row0_word f g root (moment (verticalShiftQuot g (0:S) 0)) row0Shift
      (fun k _=>read_row0_shift g k)
  have nd : archiveCenterNodal (0:Fin 3) g (0:S) p d (omitThree (0:Fin 3))=
      ⟨Packing.read g (centerZeroR 0)*Packing.read g (row0WordExpr row0Hop),
        -Packing.read g (centerZeroR 0)*Packing.read g (row0WordExpr row0Shift)-
          Packing.read g centerZeroDefect*Packing.read g (row0WordExpr row0Head),
        -Packing.read g centerZeroDefect*Packing.read g (row0WordExpr row0Hop)⟩ := by
    simpa only [e,h,j,pz,p5,hd,neg_one_mul] using
      ordinary_nodal_suffix (0:Fin 3) g (0:S) p d (0:Fin 3)
  change archiveCenterZE 0 (0:S) (g*(ordinaryPair p 0).z) ((ordinaryPair p 0).z-(ordinaryPair p 0).x)
    (archiveCenterNodal 0 g 0 p d (omitThree 0))=_
  rw [pz,px,mul_one,center_zero_ZE,center_zero_BE,nd]
  have one : Packing.read g centerZeroOne=1 := by
    simp [centerZeroOne,Packing.read,IntegerPolyRootReplay.eval]
  simp only [row0ZExpr,Packing.read,center_zero_X_read,one,Int.cast_neg,Int.cast_ofNat]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
