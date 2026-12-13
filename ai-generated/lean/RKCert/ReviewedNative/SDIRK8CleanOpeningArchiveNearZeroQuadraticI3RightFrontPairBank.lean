module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMap
import Mathlib.Tactic.Ring

@[expose] public section

/-! Transpose the cheap front contraction onto six already
paid quadratic head products. Both mass and defect share
one graded power bank; no concrete coefficient is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (a0 a1 a2 rearHop dotFour wedge)
open ArchiveQ0.ExteriorPencil (Kernels)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

def quadraticI3FrontHeadAmps (v : R) : Fin 3→R := ![a0 (1:R) v,a1 (1:R) v,a2 v]

def quadraticI3FrontHeadLin (M : Fin 3→Fin 4→R) (c : Fin 3→R) (j : Fin 4) : R :=
  c 0*M 0 j+c 1*M 1 j+c 2*M 2 j

def quadraticI3FrontMomentRows (g : R) (s : ℕ) : Fin 3→Fin 4→R :=
  fun i j=>(![
    -(g^3)*(mass (j.val+s):R)+g^2*(mass (1+j.val+s):R),
    -(g^2)*(mass (1+j.val+s):R)+g*(mass (2+j.val+s):R),
    -g*(mass (2+j.val+s):R)+(mass (3+j.val+s):R)] : Fin 3→R) i

def quadraticI3FrontStrictRows (g : R) : Fin 3→Fin 4→R :=
  fun i j=>quadraticI3FrontMomentRows g 2 i j-g*quadraticI3FrontMomentRows g 1 i j

def quadraticI3FrontGradeRows (g : R) : Fin 3→Fin 4→R :=
  fun i j=>(![
    -3*g^2*(mass (j.val+2):R)+2*g*(mass (1+j.val+2):R),
    -2*g*(mass (1+j.val+2):R)+(mass (2+j.val+2):R),
    -(mass (2+j.val+2):R)] : Fin 3→R) i

private theorem i3_front_moment_rows (g v : R) (s : ℕ) :
    quadraticI3FrontHeadLin (quadraticI3FrontMomentRows g s) (quadraticI3FrontHeadAmps v)=
      quadraticI3FrontMomentVector g v s := by
  funext j
  have A : a0 g v=g^2*a0 (1:R) v := by simp [a0] <;> ring
  have B : a1 g v=g*a1 (1:R) v := by simp [a1] <;> ring
  simp [quadraticI3FrontHeadLin,quadraticI3FrontHeadAmps,quadraticI3FrontMomentRows,
    quadraticI3FrontMomentVector,rearHop,dotFour,A,B] <;> ring

private theorem i3_front_strict_rows (g v : R) :
    quadraticI3FrontHeadLin (quadraticI3FrontStrictRows g) (quadraticI3FrontHeadAmps v)=
      quadraticI3FrontStrict g v := by
  funext j
  rw [quadratic_I3_front_strict_moment_difference,←i3_front_moment_rows g v 2,←i3_front_moment_rows g v 1]
  simp only [quadraticI3FrontHeadLin,quadraticI3FrontStrictRows]
  ring

private theorem i3_front_grade_rows (g v : R) :
    quadraticI3FrontHeadLin (quadraticI3FrontGradeRows g) (quadraticI3FrontHeadAmps v)=
      quadraticI3FrontMomentGradeDerivative g v := by
  funext j
  simp [quadraticI3FrontHeadLin,quadraticI3FrontHeadAmps,quadraticI3FrontGradeRows,
    quadraticI3FrontMomentGradeDerivative] <;> ring

def quadraticI3SixPairSum (w p : Fin 6→R) : R :=
  w 0*p 0+w 1*p 1+w 2*p 2+w 3*p 3+w 4*p 4+w 5*p 5

def quadraticI3SymmetricFrontCoeffs (M N : Fin 3→Fin 4→R) (k l : Fin 4) : Fin 6→R :=
  let b:=fun i j=>wedge (M i) (N j) k l
  ![b 0 0,b 0 1+b 1 0,b 0 2+b 2 0,b 1 1,b 1 2+b 2 1,b 2 2]

def quadraticI3FrontPairBank (M N : Fin 3→Fin 4→R) (r : Kernels R) : Fin 6→R :=
  fun i=>ArchiveQ0.ExteriorPencil.contract (fun k l=>r k l*quadraticI3SymmetricFrontCoeffs M N k l i)

def quadraticI3FrontMassBank (g : R) (r : Kernels R) : Fin 6→R :=
  quadraticI3FrontPairBank (quadraticI3FrontMomentRows g 2) (quadraticI3FrontMomentRows g 1) r

def quadraticI3FrontDefectBank (g : R) (r : Kernels R) : Fin 6→R :=
  quadraticI3FrontPairBank (quadraticI3FrontStrictRows g) (quadraticI3FrontGradeRows g) r

private theorem i3_front_sym_read (M N : Fin 3→Fin 4→R) (v : R) (k l : Fin 4) :
    wedge (quadraticI3FrontHeadLin M (quadraticI3FrontHeadAmps v))
      (quadraticI3FrontHeadLin N (quadraticI3FrontHeadAmps v)) k l=
      quadraticI3SixPairSum (quadraticI3SymmetricFrontCoeffs M N k l) (quadraticI3RearPairs v) := by
  simp [quadraticI3FrontHeadLin,quadraticI3FrontHeadAmps,quadraticI3SixPairSum,
    quadraticI3SymmetricFrontCoeffs,quadraticI3RearPairs,wedge] <;> ring

private theorem i3_front_contract_interchange (r : Kernels R) (w : Fin 4→Fin 4→Fin 6→R) (p : Fin 6→R) :
    ArchiveQ0.ExteriorPencil.contract (fun k l=>r k l*quadraticI3SixPairSum (w k l) p)=
      quadraticI3SixPairSum (fun i=>ArchiveQ0.ExteriorPencil.contract (fun k l=>r k l*w k l i)) p := by
  simp only [ArchiveQ0.ExteriorPencil.contract,quadraticI3SixPairSum]
  ring

theorem quadratic_I3_left_mass_front_bank (g v : R) (r : Kernels R) :
    quadraticI3LeftMassPairDot g v r=quadraticI3SixPairSum (quadraticI3FrontMassBank g r) (quadraticI3RearPairs v) := by
  unfold quadraticI3LeftMassPairDot quadraticI3LeftMassWeight quadraticI3FrontMassBank quadraticI3FrontPairBank
  rw [←i3_front_moment_rows g v 2,←i3_front_moment_rows g v 1]
  simp only [i3_front_sym_read]
  exact i3_front_contract_interchange r (quadraticI3SymmetricFrontCoeffs
    (quadraticI3FrontMomentRows g 2) (quadraticI3FrontMomentRows g 1)) (quadraticI3RearPairs v)

theorem quadratic_I3_left_defect_front_bank (g v : R) (r : Kernels R) :
    quadraticI3LeftDefectPairDot g v r=quadraticI3SixPairSum (quadraticI3FrontDefectBank g r) (quadraticI3RearPairs v) := by
  unfold quadraticI3LeftDefectPairDot quadraticI3LeftDefectWeight quadraticI3FrontDefectBank quadraticI3FrontPairBank
  rw [←i3_front_strict_rows g v,←i3_front_grade_rows g v]
  simp only [i3_front_sym_read]
  exact i3_front_contract_interchange r (quadraticI3SymmetricFrontCoeffs
    (quadraticI3FrontStrictRows g) (quadraticI3FrontGradeRows g)) (quadraticI3RearPairs v)

theorem quadratic_I3_shared_front_pair_grade (g d v : R) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit d v p) (r : Kernels R) :
    quadraticI3SixPairSum (quadraticI3FrontMassBank g r) (quadraticSharedPairs d p)=
      d^6*quadraticI3LeftMassPairDot g v r ∧
    quadraticI3SixPairSum (quadraticI3FrontDefectBank g r) (quadraticSharedPairs d p)=
      d^6*quadraticI3LeftDefectPairDot g v r := by
  rw [i3_left_shared_pair_grade d v p fit,quadratic_I3_left_mass_front_bank,quadratic_I3_left_defect_front_bank]
  constructor <;> simp only [quadraticI3SixPairSum] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
