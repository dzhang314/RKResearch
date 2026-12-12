module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveMiddleNormalizedReads
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CompactCofactors
import Mathlib.Tactic.Ring

@[expose] public section

/-! Center-one middle-pair reads from any fitted compact columns
and the three actual raw cofactor reads. This specializes the
existing signed middle identities, with no polynomial calculation,
pivot, or zero/nonzero inference about a cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneMiddleX : Expr := .atom [0,1]
def centerOneMiddleOne : Expr := .atom [1]
def centerOneMiddleGuard : ℤ := rearGuard (559:ℤ)
def centerOneMiddleEntry (C : Fin 4→Fin 3→ZP) (i : Fin 4) (j : Fin 3) : Expr := .atom (C i j)

def centerOneMiddleZ3 (C : Fin 4→Fin 3→ZP) (r : Fin 3→Expr) : Expr :=
  .coeff (-1) (r 0 ⊠ centerOneMiddleEntry C 1 0 ⊞ r 2 ⊠ centerOneMiddleEntry C 3 0)

def centerOneMiddleZ4 (C : Fin 4→Fin 3→ZP) (r : Fin 3→Expr) : Expr :=
  .coeff (-1) (r 0 ⊠ centerOneMiddleEntry C 2 0 ⊞ r 1 ⊠ centerOneMiddleEntry C 3 0)

def centerOneMiddleX3 (C : Fin 4→Fin 3→ZP) (r : Fin 3→Expr) : Expr :=
  .coeff (-554) (centerOneMiddleX ⊠ centerOneMiddleZ3 C r) ⊟
    centerOneMiddleX ⊠ centerOneMiddleX ⊠
      (r 0 ⊠ centerOneMiddleEntry C 1 1 ⊞ r 2 ⊠ centerOneMiddleEntry C 3 1) ⊞
    .coeff centerOneMiddleGuard (centerOneMiddleX ⊠
      (r 0 ⊠ centerOneMiddleEntry C 0 0 ⊞ r 2 ⊠ centerOneMiddleEntry C 2 0))

def centerOneMiddleX4 (C : Fin 4→Fin 3→ZP) (r : Fin 3→Expr) : Expr :=
  (centerOneMiddleOne ⊟ .coeff 4 centerOneMiddleX) ⊠ centerOneMiddleZ4 C r ⊞
    centerOneMiddleX ⊠ centerOneMiddleX ⊠
      (r 0 ⊠ centerOneMiddleEntry C 2 1 ⊞ r 1 ⊠ centerOneMiddleEntry C 3 1)

variable {R : Type*} [CommRing R]

private theorem center_one_middle_x_read (g : R) : Packing.read g centerOneMiddleX=g := by
  simp [centerOneMiddleX,Packing.read,IntegerPolyRootReplay.eval]

private theorem center_one_middle_one_read (g : R) : Packing.read g centerOneMiddleOne=1 := by
  simp [centerOneMiddleOne,Packing.read,IntegerPolyRootReplay.eval]

private theorem center_one_middle_guard_cast : (centerOneMiddleGuard:R)=rearGuard (559:R) := by
  simp only [centerOneMiddleGuard,rearGuard,Int.cast_pow,Int.cast_mul,Int.cast_sub,
    Int.cast_one,Int.cast_ofNat]

abbrev CenterOneMiddlePairFits (g : R) (C : Fin 4→Fin 3→ZP) (E : Fin 3→Expr) : Prop :=
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  (p 3).x=Packing.read g (centerOneMiddleX3 C E) ∧
    (p 3).z=Packing.read g (centerOneMiddleZ3 C E) ∧
    (p 4).x=Packing.read g (centerOneMiddleX4 C E) ∧
    (p 4).z=Packing.read g (centerOneMiddleZ4 C E)

/-- Use the same three actual cofactor reads in both middle pairs.
The rear guard vanishes at V=1 before any other step. -/
theorem actual_center_one_middle_pairs_of_reads (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (E : Fin 3→Expr)
    (cof : ∀i : Fin 3,archiveRawNormalizedR g (559:R) (1:R) i.castSucc=Packing.read g (E i)) :
    CenterOneMiddlePairFits g C E := by
  let r:=archiveRawNormalizedR g (559:R) (1:R)
  let p:=reducedClockDeck g (559:R) (1:R) r
  have r0 : r 0=Packing.read g (E 0) := cof 0
  have r1 : r 1=Packing.read g (E 1) := cof 1
  have r2 : r 2=Packing.read g (E 2) := cof 2
  have a (i : Fin 4) : (normalized g (559:R) (1:R) i).a=
      Packing.read g (centerOneMiddleEntry C i 0) := fit i 0
  have b (i : Fin 4) : (normalized g (559:R) (1:R) i).b=
      Packing.read g (centerOneMiddleEntry C i 1) := fit i 1
  have z3 : (p 3).z=Packing.read g (centerOneMiddleZ3 C E) := by
    change (reducedClockDeck g (559:R) 1 r 3).z=_
    rw [front_middle_denom_normalized,r0,r2,a 1,a 3]
    simp only [centerOneMiddleZ3,Packing.read,Int.cast_neg,Int.cast_one,neg_one_mul]
    ring
  have z4 : (p 4).z=Packing.read g (centerOneMiddleZ4 C E) := by
    change (reducedClockDeck g (559:R) 1 r 4).z=_
    rw [rear_middle_denom_normalized,r0,r1,a 2,a 3]
    simp only [centerOneMiddleZ4,Packing.read,Int.cast_neg,Int.cast_one,neg_one_mul]
    ring
  change (p 3).x=Packing.read g (centerOneMiddleX3 C E) ∧
    (p 3).z=Packing.read g (centerOneMiddleZ3 C E) ∧
    (p 4).x=Packing.read g (centerOneMiddleX4 C E) ∧
    (p 4).z=Packing.read g (centerOneMiddleZ4 C E)
  refine ⟨?_,z3,?_,z4⟩
  · change (reducedClockDeck g (559:R) 1 r 3).x=_
    rw [front_middle_numerator_normalized]
    change (cut g (559:R)+2*g)*(p 3).z-
      g^2*(r 0*(normalized g (559:R) (1:R) 1).b+r 2*(normalized g (559:R) (1:R) 3).b)+
      g*rearGuard (559:R)*(r 0*(normalized g (559:R) (1:R) 0).a+
        r 2*(normalized g (559:R) (1:R) 2).a)=_
    rw [z3,r0,r2,b 1,b 3,a 0,a 2]
    simp only [centerOneMiddleX3,Packing.read,center_one_middle_x_read,
      center_one_middle_guard_cast,cut,Int.cast_neg,Int.cast_ofNat]
    ring
  · have rear : rearGuard (1:R)=0 := by simp [rearGuard]
    change (reducedClockDeck g (559:R) 1 r 4).x=_
    rw [rear_middle_numerator_normalized]
    change (1-2*g-cut g (1:R))*(p 4).z+
      g^2*(r 0*(normalized g (559:R) (1:R) 2).b+r 1*(normalized g (559:R) (1:R) 3).b)-
      g*rearGuard (1:R)*(r 0*(normalized g (559:R) (1:R) 0).a+
        r 1*(normalized g (559:R) (1:R) 1).a)=_
    rw [z4,r0,r1,b 2,b 3,rear]
    simp only [centerOneMiddleX4,Packing.read,center_one_middle_x_read,center_one_middle_one_read,
      cut,Int.cast_ofNat,mul_zero,zero_mul,sub_zero]
    ring

theorem actual_center_one_middle_pairs_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) :
    CenterOneMiddlePairFits g C (centerOneCompactRawThree C) :=
  actual_center_one_middle_pairs_of_reads g C fit (centerOneCompactRawThree C)
    (actual_center_one_compact_raw_three_of_fit g C fit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
