module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open scoped BigOperators Matrix
variable {R : Type*} [CommRing R]

def centerFourthD (t : R) : R :=
    33*t^5 - 30*t^3 + 5*t

def centerFourthFactor (t x : R) : R :=
    33*t^4 + 33*t^3*x + 33*t^2*x^2 - 30*t^2
     + 33*t*x^3 - 30*t*x + 33*x^4 - 30*x^2
     + 5

def centerFourthRead (s x : R) : R :=
    990*s^4 + 660*s^3*x - 330*s^3 + 495*s^2*x^2
     - 330*s^2*x - 735*s^2 + 396*s*x^3 - 297*s*x^2
     - 402*s*x + 201*s + 330*x^4 - 264*x^3
     - 252*x^2 + 168*x + 66

def centerFourthDifference (s t x : R) : R :=
    990*s^3 + 990*s^2*t + 660*s^2*x - 330*s^2
     + 990*s*t^2 + 660*s*t*x - 330*s*t + 495*s*x^2
     - 330*s*x - 735*s + 990*t^3 + 660*t^2*x
     - 330*t^2 + 495*t*x^2 - 330*t*x - 735*t
     + 396*x^3 - 297*x^2 - 402*x + 201

def centerFourthMatrix (s t : R) : Matrix (Fin 4) (Fin 4) R :=
  !![(990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2  - 330*s*t - 735*s + 990*t^3 - 330*t^2  - 735*t + 201), (-396*t^4 + 360*t^2 - 60), (660*t^4 - 330*t^3 - 435*t^2 + 201*t  + 16), (-66*t^5 + 264*t^4 + 60*t^3 - 240*t^2  - 10*t + 40);
     (660*s^2 + 660*s*t - 330*s + 660*t^2  - 330*t - 402), (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2  - 330*s*t - 735*s + 594*t^3 - 330*t^2  - 375*t + 201), (330*t^3 - 330*t^2 - 102*t + 168), (594*t^4 - 66*t^3 - 375*t^2 - 39*t  + 16);
     (495*s + 495*t - 297), (660*s^2 + 660*s*t - 330*s + 264*t^2  - 330*t - 42), (165*t^2 - 297*t + 48), (264*t^3 - 66*t^2 - 42*t - 72);
     (396), (495*s + 99*t - 297), (66*t - 264), (99*t^2 - 33*t + 48)]

def centerFourthExplicitDet (A : Matrix (Fin 4) (Fin 4) R) : R :=
    A 0 0*A 1 1*A 2 2*A 3 3
    - A 0 0*A 1 1*A 2 3*A 3 2
    - A 0 0*A 1 2*A 2 1*A 3 3
    + A 0 0*A 1 2*A 2 3*A 3 1
    + A 0 0*A 1 3*A 2 1*A 3 2
    - A 0 0*A 1 3*A 2 2*A 3 1
    - A 0 1*A 1 0*A 2 2*A 3 3
    + A 0 1*A 1 0*A 2 3*A 3 2
    + A 0 1*A 1 2*A 2 0*A 3 3
    - A 0 1*A 1 2*A 2 3*A 3 0
    - A 0 1*A 1 3*A 2 0*A 3 2
    + A 0 1*A 1 3*A 2 2*A 3 0
    + A 0 2*A 1 0*A 2 1*A 3 3
    - A 0 2*A 1 0*A 2 3*A 3 1
    - A 0 2*A 1 1*A 2 0*A 3 3
    + A 0 2*A 1 1*A 2 3*A 3 0
    + A 0 2*A 1 3*A 2 0*A 3 1
    - A 0 2*A 1 3*A 2 1*A 3 0
    - A 0 3*A 1 0*A 2 1*A 3 2
    + A 0 3*A 1 0*A 2 2*A 3 1
    + A 0 3*A 1 1*A 2 0*A 3 2
    - A 0 3*A 1 1*A 2 2*A 3 0
    - A 0 3*A 1 2*A 2 0*A 3 1
    + A 0 3*A 1 2*A 2 1*A 3 0


/-- Exact four-stage expansion, separate from all centered
polynomial arithmetic. -/
theorem det_fin_four_eq_center_explicit (A : Matrix (Fin 4) (Fin 4) R) :
    A.det=centerFourthExplicitDet A := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change
      (-1:R)^0*A 0 0*(A 1 1*A 2 2*A 3 3 - A 1 1*A 2 3*A 3 2 - A 1 2*A 2 1*A 3 3 + A 1 2*A 2 3*A 3 1 + A 1 3*A 2 1*A 3 2 - A 1 3*A 2 2*A 3 1) +
      (-1:R)^1*A 0 1*(A 1 0*A 2 2*A 3 3 - A 1 0*A 2 3*A 3 2 - A 1 2*A 2 0*A 3 3 + A 1 2*A 2 3*A 3 0 + A 1 3*A 2 0*A 3 2 - A 1 3*A 2 2*A 3 0) +
      (-1:R)^2*A 0 2*(A 1 0*A 2 1*A 3 3 - A 1 0*A 2 3*A 3 1 - A 1 1*A 2 0*A 3 3 + A 1 1*A 2 3*A 3 0 + A 1 3*A 2 0*A 3 1 - A 1 3*A 2 1*A 3 0) +
      (-1:R)^3*A 0 3*(A 1 0*A 2 1*A 3 2 - A 1 0*A 2 2*A 3 1 - A 1 1*A 2 0*A 3 2 + A 1 1*A 2 2*A 3 0 + A 1 2*A 2 0*A 3 1 - A 1 2*A 2 1*A 3 0) = _
  simp only [centerFourthExplicitDet]
  norm_num
  <;> ring

theorem center_fourth_factor_identity (t x : R) :
    (x-t)*centerFourthFactor t x=centerFourthD x-centerFourthD t := by
  simp only [centerFourthFactor,centerFourthD]
  ring

theorem center_fourth_diff_identity (s t x : R) :
    (s-t)*centerFourthDifference s t x=centerFourthRead s x-centerFourthRead t x := by
  simp only [centerFourthDifference,centerFourthRead]
  ring

def centerFourthEval (s t x : R) (j : Fin 4) : R :=
  ∑ i : Fin 4,centerFourthMatrix s t i j*x^i.val

theorem center_fourth_actual_column_reads (s t x : R)
    (root : centerFourthFactor t x=0) :
    centerFourthEval s t x 0=centerFourthDifference s t x ∧
    centerFourthEval s t x 1=x*centerFourthDifference s t x ∧
    centerFourthEval s t x 2=centerFourthRead t x ∧
    centerFourthEval s t x 3=x*centerFourthRead t x := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [centerFourthEval,Fin.sum_univ_four,centerFourthMatrix,centerFourthDifference,centerFourthRead]
    change (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 990*t^3 - 330*t^2      - 735*t + 201)*x^0 + (660*s^2 + 660*s*t - 330*s + 660*t^2      - 330*t - 402)*x^1 + (495*s + 495*t - 297)*x^2 + (396)*x^3 = _
    ring
  · have zero := congrArg (fun y : R=>(12)*y) root
    simp only [mul_zero,centerFourthFactor] at zero
    simp only [centerFourthEval,Fin.sum_univ_four,centerFourthMatrix,centerFourthDifference,centerFourthRead]
    change (-396*t^4 + 360*t^2 - 60)*x^0 + (990*s^3 + 990*s^2*t - 330*s^2 + 990*s*t^2      - 330*s*t - 735*s + 594*t^3 - 330*t^2      - 375*t + 201)*x^1 + (660*s^2 + 660*s*t - 330*s + 264*t^2      - 330*t - 42)*x^2 + (495*s + 99*t - 297)*x^3 = _
    linear_combination -zero
  · have zero := congrArg (fun y : R=>(10)*y) root
    simp only [mul_zero,centerFourthFactor] at zero
    simp only [centerFourthEval,Fin.sum_univ_four,centerFourthMatrix,centerFourthDifference,centerFourthRead]
    change (660*t^4 - 330*t^3 - 435*t^2 + 201*t      + 16)*x^0 + (330*t^3 - 330*t^2 - 102*t + 168)*x^1 + (165*t^2 - 297*t + 48)*x^2 + (66*t - 264)*x^3 = _
    linear_combination -zero
  · have zero := congrArg (fun y : R=>(2*t + 10*x - 8)*y) root
    simp only [mul_zero,centerFourthFactor] at zero
    simp only [centerFourthEval,Fin.sum_univ_four,centerFourthMatrix,centerFourthDifference,centerFourthRead]
    change (-66*t^5 + 264*t^4 + 60*t^3 - 240*t^2      - 10*t + 40)*x^0 + (594*t^4 - 66*t^3 - 375*t^2 - 39*t      + 16)*x^1 + (264*t^3 - 66*t^2 - 42*t - 72)*x^2 + (99*t^2 - 33*t + 48)*x^3 = _
    linear_combination -zero

#print axioms det_fin_four_eq_center_explicit
#print axioms center_fourth_actual_column_reads
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
