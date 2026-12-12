module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveMiddleNormalizedReads
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ColumnCollect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The specialized center-zero deck, factored through the already
checked normalized columns and three cofactors. No new coefficient
list, modulus, or inverse is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck NormalizedTable
open VerticalCenter2Suffix
open VerticalCenter2Coefficients (smallCoeffs eval_small_coeffs)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (undo residualCofactors)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerZeroX : Expr := .atom [0,1]
def centerZeroOne : Expr := .atom [1]
def centerZeroR (i : Fin 3) : Expr := .atom (rawCenter0Residue i)
def centerZeroEntry (i : Fin 4) (j : Fin 3) : Expr := .atom (smallCoeffs (allColumnData i j))
def centerZeroGuard : ℤ := rearGuard (559:ℤ)

def centerZeroOrdinaryPair : Fin 3→Pair Expr :=
  ![⟨.coeff 560 centerZeroX,centerZeroOne⟩,⟨.coeff 1119 centerZeroX,centerZeroOne⟩,
    ⟨centerZeroX ⊠ (.coeff centerZeroGuard (centerZeroR 1) ⊟ .coeff 556 (centerZeroR 0)),
      centerZeroR 0⟩]

def centerZeroZ3 : Expr :=
  .coeff (-1) (centerZeroR 0 ⊠ centerZeroEntry 1 0 ⊞ centerZeroR 2 ⊠ centerZeroEntry 3 0)

def centerZeroZ4 : Expr :=
  .coeff (-1) (centerZeroR 0 ⊠ centerZeroEntry 2 0 ⊞ centerZeroR 1 ⊠ centerZeroEntry 3 0)

def centerZeroX3 : Expr :=
  .coeff (-554) (centerZeroX ⊠ centerZeroZ3) ⊟
    centerZeroX ⊠ centerZeroX ⊠
      (centerZeroR 0 ⊠ centerZeroEntry 1 1 ⊞ centerZeroR 2 ⊠ centerZeroEntry 3 1) ⊞
    .coeff centerZeroGuard (centerZeroX ⊠
      (centerZeroR 0 ⊠ centerZeroEntry 0 0 ⊞ centerZeroR 2 ⊠ centerZeroEntry 2 0))

def centerZeroX4 : Expr :=
  (centerZeroOne ⊟ .coeff 5 centerZeroX) ⊠ centerZeroZ4 ⊞
    centerZeroX ⊠ centerZeroX ⊠
      (centerZeroR 0 ⊠ centerZeroEntry 2 1 ⊞ centerZeroR 1 ⊠ centerZeroEntry 3 1)

def centerZeroDefect : Expr := .coeff 2 (centerZeroX ⊠ centerZeroR 2)

def centerZeroSuffixProducts : Fin 3→Expr :=
  ![centerZeroZ3 ⊠ centerZeroZ4,
    centerZeroZ3 ⊠ centerZeroX4 ⊞ centerZeroX3 ⊠ centerZeroZ4,
    centerZeroX3 ⊠ centerZeroX4]

variable {S : Type*} [CommRing S]

theorem center_zero_X_read (g : S) : Packing.read g centerZeroX=g := by
  simp [centerZeroX,Packing.read,IntegerPolyRootReplay.eval]

private theorem read_one (g : S) : Packing.read g centerZeroOne=1 := by
  simp [centerZeroOne,Packing.read,IntegerPolyRootReplay.eval]

private theorem guard_cast : (centerZeroGuard:S)=rearGuard (559:S) := by
  simp only [centerZeroGuard,rearGuard,Int.cast_pow,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_ofNat]

private theorem r_read (f : PointField→+*S) (g : S) (i : Fin 3) :
    archiveRawNormalizedR g (559:S) 0 i.castSucc=Packing.read g (centerZeroR i) :=
  actual_center_zero_cofactor_residue f g i

private theorem a_read (f : PointField→+*S) (g : S) (i : Fin 4) :
    (normalized g (559:S) 0 i).a=Packing.read g (centerZeroEntry i 0) := by
  change _=eval (smallCoeffs (allColumnData i 0)) g
  rw [eval_small_coeffs f]
  exact actual_center_zero_all_entries g i 0

private theorem b_read (f : PointField→+*S) (g : S) (i : Fin 4) :
    (normalized g (559:S) 0 i).b=Packing.read g (centerZeroEntry i 1) := by
  change _=eval (smallCoeffs (allColumnData i 1)) g
  rw [eval_small_coeffs f]
  exact actual_center_zero_all_entries g i 1

def readCenterZeroPair (g : S) (p : Pair Expr) : Pair S :=
  ⟨Packing.read g p.x,Packing.read g p.z⟩

omit [CommRing S] in
private theorem read_pair_ext (a b : Pair S) (h : a.x=b.x) (k : a.z=b.z) : a=b := by
  cases a
  cases b
  simp_all

theorem actual_center_zero_ordinary_pair_expr (f : PointField→+*S) (g : S) (i : Fin 3) :
    ordinaryPair (archiveRawReducedDeck g (559:S) 0) i=
      readCenterZeroPair g (centerZeroOrdinaryPair i) := by
  let r:=archiveRawNormalizedR g (559:S) 0
  have hr0 : r 0=Packing.read g (centerZeroR 0) := r_read f g 0
  have hr1 : r 1=Packing.read g (centerZeroR 1) := r_read f g 1
  apply read_pair_ext
  · fin_cases i
    · change g*(1+559)=Packing.read g (.coeff 560 centerZeroX)
      simp only [Packing.read,center_zero_X_read,Int.cast_ofNat]
      ring
    · change g*(1+2*559)=Packing.read g (.coeff 1119 centerZeroX)
      simp only [Packing.read,center_zero_X_read,Int.cast_ofNat]
      ring
    · change reducedCofactors g (559:S) 0 r 1=
        Packing.read g (centerZeroX ⊠ (.coeff centerZeroGuard (centerZeroR 1) ⊟
          .coeff 556 (centerZeroR 0)))
      simp [reducedCofactors,undo,residualCofactors,cut,hr0,hr1,Packing.read,center_zero_X_read,guard_cast]
      ring
  · fin_cases i
    · exact (read_one g).symm
    · exact (read_one g).symm
    · exact hr0

theorem actual_center_zero_marked_pair_exprs (f : PointField→+*S) (g : S) :
    let p:=archiveRawReducedDeck g (559:S) 0
    (p 3).x=Packing.read g centerZeroX3 ∧ (p 3).z=Packing.read g centerZeroZ3 ∧
      (p 4).x=Packing.read g centerZeroX4 ∧ (p 4).z=Packing.read g centerZeroZ4 := by
  let r:=archiveRawNormalizedR g (559:S) 0
  let p:=reducedClockDeck g (559:S) (0:S) r
  change (p 3).x=Packing.read g centerZeroX3 ∧ (p 3).z=Packing.read g centerZeroZ3 ∧
    (p 4).x=Packing.read g centerZeroX4 ∧ (p 4).z=Packing.read g centerZeroZ4
  have hr0 : r 0=Packing.read g (centerZeroR 0) := r_read f g 0
  have hr1 : r 1=Packing.read g (centerZeroR 1) := r_read f g 1
  have hr2 : r 2=Packing.read g (centerZeroR 2) := r_read f g 2
  have rear : rearGuard (0:S)=0 := by simp [rearGuard]
  have z3 : (p 3).z=Packing.read g centerZeroZ3 := by
    change (reducedClockDeck g (559:S) 0 r 3).z=_
    rw [front_middle_denom_normalized,hr0,hr2,a_read f,a_read f]
    simp only [centerZeroZ3,Packing.read,Int.cast_neg,Int.cast_one,neg_one_mul]
    ring
  have z4 : (p 4).z=Packing.read g centerZeroZ4 := by
    change (reducedClockDeck g (559:S) 0 r 4).z=_
    rw [rear_middle_denom_normalized,hr0,hr1,a_read f,a_read f]
    simp only [centerZeroZ4,Packing.read,Int.cast_neg,Int.cast_one,neg_one_mul]
    ring
  refine ⟨?_,z3,?_,z4⟩
  · change (reducedClockDeck g (559:S) 0 r 3).x=_
    rw [front_middle_numerator_normalized]
    change (cut g (559:S)+2*g)*(p 3).z-
      g^2*(r 0*(normalized g (559:S) 0 1).b+r 2*(normalized g (559:S) 0 3).b)+
      g*rearGuard (559:S)*(r 0*(normalized g (559:S) 0 0).a+r 2*(normalized g (559:S) 0 2).a)=_
    rw [z3,hr0,hr2,b_read f,b_read f,a_read f,a_read f]
    simp only [centerZeroX3,Packing.read,center_zero_X_read,guard_cast,cut,Int.cast_neg,Int.cast_ofNat]
    ring
  · change (reducedClockDeck g (559:S) 0 r 4).x=_
    rw [rear_middle_numerator_normalized]
    change (1-2*g-cut g (0:S))*(p 4).z+
      g^2*(r 0*(normalized g (559:S) 0 2).b+r 1*(normalized g (559:S) 0 3).b)-
      g*rearGuard (0:S)*(r 0*(normalized g (559:S) 0 0).a+r 1*(normalized g (559:S) 0 1).a)=_
    rw [z4,hr0,hr1,b_read f,b_read f,rear]
    simp only [centerZeroX4,Packing.read,center_zero_X_read,read_one,cut,Int.cast_ofNat,
      sub_zero,mul_zero,zero_mul]
    ring

theorem actual_center_zero_fifth_z_defect_exprs (f : PointField→+*S) (g : S) :
    (archiveRawReducedDeck g (559:S) 0 5).z=Packing.read g (centerZeroR 0) ∧
      -g*verticalRest (0:Fin 3) (0:S)*archiveRawNormalizedR g (559:S) 0 2=
        Packing.read g centerZeroDefect := by
  refine ⟨r_read f g 0,?_⟩
  rw [center_zero_defect]
  have r2 : archiveRawNormalizedR g (559:S) 0 2=Packing.read g (centerZeroR 2) := r_read f g 2
  rw [r2]
  simp only [centerZeroDefect,Packing.read,center_zero_X_read,Int.cast_ofNat,mul_assoc]

theorem actual_center_zero_suffix_product_exprs (f : PointField→+*S) (g : S) :
    let p:=archiveRawReducedDeck g (559:S) 0
    (p 3).z*(p 4).z=Packing.read g (centerZeroSuffixProducts 0) ∧
      (p 3).z*(p 4).x+(p 3).x*(p 4).z=Packing.read g (centerZeroSuffixProducts 1) ∧
      (p 3).x*(p 4).x=Packing.read g (centerZeroSuffixProducts 2) := by
  obtain ⟨a,b,c,d⟩:=actual_center_zero_marked_pair_exprs f g
  dsimp only
  rw [a,b,c,d]
  exact ⟨rfl,rfl,rfl⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
