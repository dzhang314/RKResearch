module
public import ERK12WeightXCubicRemainder
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic

open Polynomial
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def cubPolynomial (x u : K) : K[X] :=
  monomial 3 1+monomial 2 u+monomial 1 (cubV x u)+monomial 0 (cubW x u)

theorem cub_polynomial_eval (x u z : K) : (cubPolynomial x u).eval z=cubShape x u z := by
  simp only [cubPolynomial,cubShape,eval_add,eval_monomial,one_mul,pow_one,pow_zero,mul_one]

private theorem record_cubic {q : K[X]} (mon : q.Monic) (degree : q.natDegree=3) :
    q=monomial 3 1+monomial 2 (q.coeff 2)+monomial 1 (q.coeff 1)+monomial 0 (q.coeff 0) := by
  have coef : q.coeff 3=1 := by rw [←degree,coeff_natDegree]; exact mon
  conv_lhs => rw [q.as_sum_range' 4 (by rw [degree];decide)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,coef]
  abel

private theorem primitive_cubic_one (x u v w : K) :
    (primitive (X^1*(monomial 3 (1:K)+monomial 2 u+monomial 1 v+monomial 0 w))).eval x=
      x^2*(x^3/5+u*x^2/4+v*x/3+w/2) := by
  simp only [mul_add,map_add,eval_add,X_pow_mul_monomial,primitive_monomial,
    eval_monomial,Nat.reduceAdd,Nat.cast_ofNat]
  ring

private theorem primitive_cubic_two (x u v w : K) :
    (primitive (X^2*(monomial 3 (1:K)+monomial 2 u+monomial 1 v+monomial 0 w))).eval x=
      x^3*(x^3/6+u*x^2/5+v*x/4+w/3) := by
  simp only [mul_add,map_add,eval_add,X_pow_mul_monomial,primitive_monomial,
    eval_monomial,Nat.reduceAdd,Nat.cast_ofNat]
  ring

/-- The two actual primitive tests read out the cubic's lower
coefficients without any sign, nonzero leading remainder, or
implicit degree drop. The one scale x is known nonzero. -/
theorem weight_x_monic_cubic_shape {q : K[X]} (mon : q.Monic) (degree : q.natDegree=3)
    {x : K} (xNe : x≠0)
    (one : (primitive (X*q)).eval x=0) (two : (primitive (X^2*q)).eval x=0) :
    q=cubPolynomial x (q.coeff 2) := by
  let u := q.coeff 2
  let v := q.coeff 1
  let w := q.coeff 0
  have rep : q=monomial 3 1+monomial 2 u+monomial 1 v+monomial 0 w := record_cubic mon degree
  have form1 : (primitive (X*q)).eval x=x^2*(x^3/5+u*x^2/4+v*x/3+w/2) := by
    have e := primitive_cubic_one x u v w
    rw [pow_one,←rep] at e
    exact e
  have form2 : (primitive (X^2*q)).eval x=x^3*(x^3/6+u*x^2/5+v*x/4+w/3) := by
    have e := primitive_cubic_two x u v w
    rwa [←rep] at e
  rw [form1] at one
  rw [form2] at two
  have p1 := (mul_eq_zero.mp one).resolve_left (pow_ne_zero _ xNe)
  have p2 := (mul_eq_zero.mp two).resolve_left (pow_ne_zero _ xNe)
  have paidV : x*(v+(6/5:K)*x*(u+x))=0 := by
    linear_combination (-24:K)*p1+(36:K)*p2
  have V : v=cubV x u := by
    have e := (mul_eq_zero.mp paidV).resolve_left xNe
    simp only [cubV]
    linear_combination e
  have W : w=cubW x u := by
    rw [V,cubV] at p1
    simp only [cubW]
    linear_combination (2:K)*p1
  change q=cubPolynomial x u
  calc
    q=monomial 3 1+monomial 2 u+monomial 1 v+monomial 0 w := rep
    _=cubPolynomial x u := by rw [V,W] <;> rfl

#print axioms weight_x_monic_cubic_shape

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
