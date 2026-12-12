module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Row0ZExpr
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! All three actual ordinary center-zero A/Z entries, reusing
the already checked signed terminal atoms and suffix residues.
This supplies only a symbolic read, not a new computed remainder. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut IntegralWord ArchiveQ0 NormalizedTable
open VerticalCenter2Suffix VerticalCenter0Record
open VerticalCenter2Coefficients (read_suffix_products)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerZeroFirstTap (i : Fin 3) : Fin 3 := ![1,0,0] i
def centerZeroSecondTap (i : Fin 3) : Fin 3 := ![2,2,1] i

def centerZeroWordExpr (i : Fin 3) (t : ℕ→Expr) : Expr :=
  let a:=centerZeroOrdinaryPair (centerZeroFirstTap i)
  let b:=centerZeroOrdinaryPair (centerZeroSecondTap i)
  .coeff 2 (a.z⊠b.z⊠row0SuffixExpr t 2) ⊟
    (a.z⊠b.x⊞a.x⊠b.z)⊠row0SuffixExpr t 1 ⊞ a.x⊠b.x⊠row0SuffixExpr t 0

def centerZeroQExpr (i : Fin 3) : Expr := centerZeroX⊠(centerZeroOrdinaryPair i).z
def centerZeroYExpr (i : Fin 3) : Expr := (centerZeroOrdinaryPair i).z⊟(centerZeroOrdinaryPair i).x

def centerZeroMainCoeff (i : Fin 3) : Expr :=
  (.coeff (-24) (centerZeroQExpr i) ⊞ .coeff 12 (centerZeroYExpr i)) ⊠ centerZeroR 0 ⊞
    .coeff 12 ((centerZeroOrdinaryPair i).z⊠centerZeroDefect)

def centerZeroRearCoeff (i : Fin 3) : Expr :=
  .coeff 12 (centerZeroQExpr i) ⊟ .coeff 4 (centerZeroYExpr i)

def centerZeroTailExpr (i : Fin 3) : Expr :=
  centerZeroR 0 ⊠ centerZeroWordExpr i row0Shift ⊞ centerZeroDefect ⊠ centerZeroWordExpr i row0Head

def centerZeroBEExpr (i : Fin 3) : Expr :=
  centerZeroMainCoeff i ⊠ centerZeroWordExpr i row0Hop ⊞ centerZeroRearCoeff i ⊠ centerZeroTailExpr i

def centerZeroZExpr (i : Fin 3) : Expr :=
  let y:=centerZeroYExpr i
  let w:=centerZeroQExpr i⊟y
  (y⊠y⊠centerZeroMainCoeff i ⊞ .coeff 12 (w⊠w⊠w⊠centerZeroR 0)) ⊠ centerZeroWordExpr i row0Hop ⊞
    (y⊠y⊠centerZeroRearCoeff i) ⊠ centerZeroTailExpr i

def centerZeroForwardExpr (n q : Expr) : Expr :=
  .coeff (-3360) (q⊠q⊠q) ⊞ .coeff 30 (n⊠q⊠q) ⊞
    .coeff 8343 (n⊠n⊠q) ⊟ .coeff 2226 (n⊠n⊠n)

def centerZeroAExpr (i : Fin 3) : Expr :=
  centerZeroForwardExpr (centerZeroOrdinaryPair i).x (centerZeroQExpr i) ⊠ centerZeroBEExpr i

private theorem center_zero_first_tap (i : Fin 3) :
    firstMark i=archiveOpeningIndex (omitThree (centerZeroFirstTap i)) := by
  fin_cases i <;> rfl

private theorem center_zero_second_tap (i : Fin 3) :
    secondMark i=archiveOpeningIndex (omitThree (centerZeroSecondTap i)) := by
  fin_cases i <;> rfl

variable {S : Type*} [CommRing S]

private theorem read_center_zero_head (g : S) (j : ℕ) (h : j≤4) :
    signedArchiveFlow g (0:S) [] j=Packing.read g (row0Head j) := by
  rw [center_zero_head g j (by omega)]
  simp [row0Head,Packing.read,IntegerPolyRootReplay.eval]

private theorem read_center_zero_hop (g : S) (j : ℕ) (h : j≤4) :
    signedArchiveFlow g (0:S) [none] j=Packing.read g (row0Hop j) := by
  rw [center_zero_hop g j h]
  simp [row0Hop,Packing.read,IntegerPolyRootReplay.eval]
  ring

private theorem read_center_zero_shift (g : S) (j : ℕ) :
    moment (verticalShiftQuot g (0:S) 0) j=Packing.read g (row0Shift j) := by
  rw [center_zero_shift]
  simp [row0Shift,Packing.read,IntegerPolyRootReplay.eval]
  ring

private theorem read_center_zero_word (f : PointField→+*S) (g : S) (root : eval monicComplement g=0)
    (i : Fin 3) (t : ℕ→S) (e : ℕ→Expr) (read_t : ∀j≤4,t j=Packing.read g (e j)) :
    let p:=archiveRawReducedDeck g (559:S) 0
    finishWord p i (readSuffix g p t)=Packing.read g (centerZeroWordExpr i e) := by
  let p:=archiveRawReducedDeck g (559:S) (0:S)
  have a : p (firstMark i)=readCenterZeroPair g (centerZeroOrdinaryPair (centerZeroFirstTap i)) := by
    rw [center_zero_first_tap]
    exact actual_center_zero_ordinary_pair_expr f g (centerZeroFirstTap i)
  have b : p (secondMark i)=readCenterZeroPair g (centerZeroOrdinaryPair (centerZeroSecondTap i)) := by
    rw [center_zero_second_tap]
    exact actual_center_zero_ordinary_pair_expr f g (centerZeroSecondTap i)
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
  change twoMarks (p (firstMark i)) (p (secondMark i)) (readSuffix g p t)=_
  rw [a,b]
  unfold twoMarks
  rw [step 0 (by decide),step 1 (by decide),step 2 (by decide)]
  simp only [centerZeroWordExpr,readCenterZeroPair,Packing.read,Int.cast_ofNat]
  ring

private theorem forward_literal (n q : S) :
    archiveForwardP (archiveCleanForwardNumerator (559:S)) n q=
      -3360*q^3+30*n*q^2+8343*n^2*q-2226*n^3 := by
  simp [archiveForwardP,archiveCleanForwardNumerator]
  ring

/-- The exact ordinary A and Z reads, without replacing either
literal row, cancelling a clock coordinate, or assuming a minor fit. -/
theorem actual_center_zero_ordinary_AZ_exprs (f : PointField→+*S) (g : S)
    (root : eval monicComplement g=0) (i : Fin 3) :
    let p:=archiveRawReducedDeck g (559:S) 0
    let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
    ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:S)) p d i=Packing.read g (centerZeroAExpr i) ∧
      ordinaryZ 0 g 0 p d i=Packing.read g (centerZeroZExpr i) := by
  let p:=archiveRawReducedDeck g (559:S) (0:S)
  let d:=-g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2
  let k:=centerZeroOrdinaryPair i
  have pa : ordinaryPair p i=readCenterZeroPair g k := actual_center_zero_ordinary_pair_expr f g i
  have pz : (ordinaryPair p i).z=Packing.read g k.z := congrArg Pair.z pa
  have px : (ordinaryPair p i).x=Packing.read g k.x := congrArg Pair.x pa
  have p5 : (p 5).z=Packing.read g (centerZeroR 0) :=
    (actual_center_zero_fifth_z_defect_exprs f g).1
  have hd : d=Packing.read g centerZeroDefect :=
    (actual_center_zero_fifth_z_defect_exprs f g).2
  have e : finishWord p i (readSuffix g p (signedArchiveFlow g (0:S) []))=
      Packing.read g (centerZeroWordExpr i row0Head) :=
    read_center_zero_word f g root i (signedArchiveFlow g (0:S) []) row0Head (read_center_zero_head g)
  have h : finishWord p i (readSuffix g p (signedArchiveFlow g (0:S) [none]))=
      Packing.read g (centerZeroWordExpr i row0Hop) :=
    read_center_zero_word f g root i (signedArchiveFlow g (0:S) [none]) row0Hop (read_center_zero_hop g)
  have j : finishWord p i (readSuffix g p (moment (verticalShiftQuot g (0:S) 0)))=
      Packing.read g (centerZeroWordExpr i row0Shift) :=
    read_center_zero_word f g root i (moment (verticalShiftQuot g (0:S) 0)) row0Shift
      (fun v _=>read_center_zero_shift g v)
  have nd : archiveCenterNodal (0:Fin 3) g (0:S) p d (omitThree i)=
      ⟨Packing.read g (centerZeroR 0)*Packing.read g (centerZeroWordExpr i row0Hop),
        -Packing.read g (centerZeroR 0)*Packing.read g (centerZeroWordExpr i row0Shift)-
          Packing.read g centerZeroDefect*Packing.read g (centerZeroWordExpr i row0Head),
        -Packing.read g k.z*Packing.read g centerZeroDefect*Packing.read g (centerZeroWordExpr i row0Hop)⟩ := by
    simpa only [e,h,j,pz,p5,hd] using ordinary_nodal_suffix (0:Fin 3) g (0:S) p d i
  have be : archiveCenterBE 0 (0:S) (g*(ordinaryPair p i).z) ((ordinaryPair p i).z-(ordinaryPair p i).x)
      (archiveCenterNodal 0 g 0 p d (omitThree i))=Packing.read g (centerZeroBEExpr i) := by
    rw [center_zero_BE,nd,pz,px]
    simp only [centerZeroBEExpr,centerZeroMainCoeff,centerZeroRearCoeff,centerZeroTailExpr,
      centerZeroQExpr,centerZeroYExpr,Packing.read,center_zero_X_read,Int.cast_neg,Int.cast_ofNat,k]
    ring
  change ordinaryA 0 g 0 (archiveCleanForwardNumerator (559:S)) p d i=Packing.read g (centerZeroAExpr i) ∧
    ordinaryZ 0 g 0 p d i=Packing.read g (centerZeroZExpr i)
  constructor
  · change archiveForwardP (archiveCleanForwardNumerator (559:S)) (ordinaryPair p i).x
      (g*(ordinaryPair p i).z) * archiveCenterBE 0 (0:S) (g*(ordinaryPair p i).z)
        ((ordinaryPair p i).z-(ordinaryPair p i).x) (archiveCenterNodal 0 g 0 p d (omitThree i))=_
    rw [be,forward_literal,pz,px]
    simp only [centerZeroAExpr,centerZeroForwardExpr,centerZeroQExpr,Packing.read,
      center_zero_X_read,Int.cast_neg,Int.cast_ofNat,k]
    ring
  · change archiveCenterZE 0 (0:S) (g*(ordinaryPair p i).z) ((ordinaryPair p i).z-(ordinaryPair p i).x)
      (archiveCenterNodal 0 g 0 p d (omitThree i))=_
    rw [center_zero_ZE,be,nd,pz,px]
    simp only [centerZeroZExpr,centerZeroBEExpr,centerZeroMainCoeff,centerZeroRearCoeff,
      centerZeroTailExpr,centerZeroQExpr,centerZeroYExpr,Packing.read,center_zero_X_read,
      Int.cast_neg,Int.cast_ofNat,k]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
