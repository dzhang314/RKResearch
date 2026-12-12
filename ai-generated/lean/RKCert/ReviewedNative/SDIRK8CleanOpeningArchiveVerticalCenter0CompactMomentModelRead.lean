module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CompactPoleMoments
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0R3ResidueCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0R2ResidueUnit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Interpret the three compact moment polynomials at the actual
oriented residue. The two signed cofactors use their verified
cubic reads. This file does not evaluate any of the moment
polynomials, the projected determinant, or a Bezout product. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
open NormalizedTable SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0Euler
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0R2
open VerticalCenter0R3
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R S : Type*} [CommRing R] [CommRing S]

def momentX : Expr := .atom [0,1]

def momentPower : ℕ→Expr
  | 0 => .atom [1]
  | n+1 => .times (momentPower n) momentX

theorem read_momentX (x : R) : Packing.read x momentX=x := by
  simp [momentX,Packing.read,IntegerPolyRootReplay.eval]

theorem read_momentPower (x : R) (n : ℕ) : Packing.read x (momentPower n)=x^n := by
  induction n with
  | zero => simp [momentPower,Packing.read,IntegerPolyRootReplay.eval]
  | succ n ih => simp only [momentPower,Packing.read,ih,read_momentX,pow_succ]

def momentLeftTap (j : Fin 4) : ℤ := J (1:ℤ) (559:ℤ) 0 j
def momentRightTap (j : Fin 4) : ℤ := W (1:ℤ) (559:ℤ) 0 j

private theorem int_moment_left_tap (j : Fin 4) :
    (momentLeftTap j:R)=J (1:R) (559:R) 0 j := by
  let f:=Int.castRingHom R
  have e:=congrFun (congrFun (J_map f 1 559) (0:Fin 4)) j
  change f (momentLeftTap j)=J (f 1) (f 559) 0 j at e
  rw [map_one,map_ofNat] at e
  exact e

private theorem int_moment_right_tap (j : Fin 4) :
    (momentRightTap j:R)=W (1:R) (559:R) 0 j := by
  let f:=Int.castRingHom R
  have e:=congrFun (congrFun (W_map f 1 559) (0:Fin 4)) j
  change f (momentRightTap j)=W (f 1) (f 559) 0 j at e
  rw [map_one,map_ofNat] at e
  exact e

def momentQSlot (n : ℕ) (j : Fin 4) : Expr :=
  .times (momentPower n)
    (.minus (.coeff (momentLeftTap j) (.atom expectedR2))
      (.coeff (momentRightTap j) (.atom expectedR3)))

def momentQExpr : Fin 4→Expr :=
  ![.atom [],momentQSlot 4 1,momentQSlot 3 2,momentQSlot 2 3]

def compactMomentExpr (j : ℕ) : Expr :=
  .plus (.plus (.plus (.coeff (mass ((0:Fin 4).val+j)) (momentQExpr 0))
    (.coeff (mass ((1:Fin 4).val+j)) (momentQExpr 1)))
    (.coeff (mass ((2:Fin 4).val+j)) (momentQExpr 2)))
    (.coeff (mass ((3:Fin 4).val+j)) (momentQExpr 3))

private theorem read_momentQSlot (x : R) (n : ℕ) (i : Fin 4) :
    Packing.read x (momentQSlot n i)=
      x^n*(eval expectedR2 x*J (1:R) (559:R) 0 i-eval expectedR3 x*W (1:R) (559:R) 0 i) := by
  simp only [momentQSlot,Packing.read,read_momentPower,int_moment_left_tap,int_moment_right_tap]
  ring

theorem actual_center_zero_packed_Q (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) (i : Fin 4) :
    Packing.read x (momentQExpr i)=compactCenterZeroQ x (559:R)
      (archiveRawNormalizedR x (559:R) 0 2) (archiveRawNormalizedR x (559:R) 0 3) i := by
  have r2:=actual_center_zero_r2_mod_cubic_of_check f x root 1073741824 r2Quotient r2Carry r2_read_check
  have r3:=actual_center_zero_r3_mod_cubic f x root
  rw [r2,r3]
  fin_cases i
  · rfl
  · exact read_momentQSlot x 4 1
  · exact read_momentQSlot x 3 2
  · exact read_momentQSlot x 2 3

/-- Indices j=3,4,5 are the three desired shared moments; the
formula is valid for any j and makes no choice of root. -/
theorem actual_center_zero_packed_moment (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) (j : ℕ) :
    Packing.read x (compactMomentExpr j)=shiftedRightMoment (compactCenterZeroQ x (559:R)
      (archiveRawNormalizedR x (559:R) 0 2) (archiveRawNormalizedR x (559:R) 0 3)) j := by
  simp only [compactMomentExpr,Packing.read,Int.cast_natCast,actual_center_zero_packed_Q f x root,
    shiftedRightMoment,dotFour]
  ring

/-- Connect the lifted exact Q to this oriented residue read using
the actual ring homomorphism, not a chosen representative. -/
theorem compact_center_zero_Q_map (f : R→+*S) (a u r s : R) :
    (fun i=>f (compactCenterZeroQ a u r s i))=compactCenterZeroQ (f a) (f u) (f r) (f s) := by
  have jMap (j : Fin 4) : f (J 1 u 0 j)=J 1 (f u) 0 j := by
    have h:=congrFun (congrFun (J_map f 1 u) (0:Fin 4)) j
    simpa only [mapKernel,map_one] using h
  have wMap (j : Fin 4) : f (W 1 u 0 j)=W 1 (f u) 0 j := by
    have h:=congrFun (congrFun (W_map f 1 u) (0:Fin 4)) j
    simpa only [mapKernel,map_one] using h
  have slotMap (n : ℕ) (j : Fin 4) :
      f (a^n*(r*J 1 u 0 j-s*W 1 u 0 j))=
        (f a)^n*(f r*J 1 (f u) 0 j-f s*W 1 (f u) 0 j) := by
    simp only [map_mul,map_pow,map_sub,jMap,wMap]
  funext i
  fin_cases i
  · exact map_zero f
  · exact slotMap 4 1
  · exact slotMap 3 2
  · exact slotMap 2 3

theorem shifted_right_moment_map (f : R→+*S) (q : Vectors R) (j : ℕ) :
    f (shiftedRightMoment q j)=shiftedRightMoment (fun i=>f (q i)) j := by
  simp only [shiftedRightMoment,dotFour,map_add,map_mul,map_natCast]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
