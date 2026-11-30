module
public import SDIRKSevenCoefficientResultant
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Small cubic Bézout elimination, with every fixed degree drop retained -/
namespace RKResearch.Certified.CoefficientResultant

open scoped Matrix BigOperators

variable {R : Type*} [CommRing R]

lemma evalCoeffs_cubic (p : Fin 4 → R) (x : R) :
    evalCoeffs p x=p 0+p 1*x+p 2*x^2+p 3*x^3 := by
  norm_num [evalCoeffs,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

def coeffWedge (p q : Fin 4 → R) (i j : Fin 4) : R := p i*q j-p j*q i

/-- Coefficients of the divided-difference Bézout form, in ascending
powers on both axes. This is a polynomial expression, not division. -/
def cubicBezout (p q : Fin 4 → R) : Matrix (Fin 3) (Fin 3) R :=
  let w := coeffWedge p q
  !![w 1 0,w 2 0,w 3 0;
     w 2 0,w 3 0+w 2 1,w 3 1;
     w 3 0,w 3 1,w 3 2]

def cubicBezoutDet (p q : Fin 4 → R) : R := (cubicBezout p q).det

def cubicRootVector (x : R) : Fin 3 → R := ![1,x,x^2]

/-- Descend through the three coefficients of the polynomial
divided difference. No division by the root or by a leading
coefficient occurs, even when the prescribed degree drops. -/
theorem cubicBezout_mulVec_of_common_root (p q : Fin 4 → R) (x : R)
    (hp : evalCoeffs p x=0) (hq : evalCoeffs q x=0) :
    cubicBezout p q *ᵥ cubicRootVector x=0 := by
  rw [evalCoeffs_cubic] at hp hq
  let t := cubicBezout p q *ᵥ cubicRootVector x
  have e2 : t 2=0 := by
    norm_num [t,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      cubicBezout,cubicRootVector,coeffWedge]
    linear_combination (p 3)*hq-(q 3)*hp
  have e1 : t 1-x*t 2=0 := by
    norm_num [t,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      cubicBezout,cubicRootVector,coeffWedge]
    linear_combination (p 2)*hq-(q 2)*hp
  have e0 : t 0-x*t 1=0 := by
    norm_num [t,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      cubicBezout,cubicRootVector,coeffWedge]
    linear_combination (p 1)*hq-(q 1)*hp
  rw [e2,mul_zero,sub_zero] at e1
  rw [e1,mul_zero,sub_zero] at e0
  change t=0
  funext j
  fin_cases j
  exacts [e0,e1,e2]

theorem cubicBezoutDet_eq_zero_of_common_root (p q : Fin 4 → R) (x : R)
    (hp : evalCoeffs p x=0) (hq : evalCoeffs q x=0) :
    cubicBezoutDet p q=0 :=
  det_zero_of_kernel_coordinate_one (cubicBezout p q) (cubicRootVector x) 0 (by rfl)
    (cubicBezout_mulVec_of_common_root p q x hp hq)

def cubicFiberMinor (p q : Fin 4 → R) : R :=
  let B := cubicBezout p q
  B 1 1*B 2 2-B 1 2*B 2 1

def cubicFiberNumerator (p q : Fin 4 → R) : R :=
  let B := cubicBezout p q
  B 1 2*B 2 0-B 2 2*B 1 0

/-- A separate fraction-free reading of the true finite spacing. The
minor needs a nonzero proof before any division or uniqueness claim. -/
theorem cubic_fiber_mul_of_common_root (p q : Fin 4 → R) (x : R)
    (hp : evalCoeffs p x=0) (hq : evalCoeffs q x=0) :
    cubicFiberMinor p q*x=cubicFiberNumerator p q := by
  let B := cubicBezout p q
  have eq := cubicBezout_mulVec_of_common_root p q x hp hq
  have x0 : cubicRootVector x 0=1 := rfl
  have x1 : cubicRootVector x 1=x := rfl
  have x2 : cubicRootVector x 2=x^2 := rfl
  have row1 := congrFun eq 1
  have row2 := congrFun eq 2
  have h1 : B 1 0+B 1 1*x+B 1 2*x^2=0 := by
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,x0,x1,x2,
      mul_one,Pi.zero_apply,add_assoc,B] using row1
  have h2 : B 2 0+B 2 1*x+B 2 2*x^2=0 := by
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,x0,x1,x2,
      mul_one,Pi.zero_apply,add_assoc,B] using row2
  change (B 1 1*B 2 2-B 1 2*B 2 1)*x=B 1 2*B 2 0-B 2 2*B 1 0
  linear_combination (B 2 2)*h1-(B 1 2)*h2

#print axioms cubicBezoutDet_eq_zero_of_common_root
#print axioms cubic_fiber_mul_of_common_root

end RKResearch.Certified.CoefficientResultant
end
