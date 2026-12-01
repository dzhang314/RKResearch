module
public import ERK12NativeCenteredCardinalFourthBezout
public import ERKNativeFinitePolynomialMultiplier
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open Polynomial
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A nontrivial affine coefficient relation of the two
primitive numerator columns on four distinct centered nodes
would make the exact degree-three quotient matrix singular. -/
theorem center_fourth_no_affine_relation
    (S : Finset K) (four : S.card=4) {s t : K} (gap : s ≠ t)
    (d : centerFourthD t=0) (h : centerFourthFactor t s=0)
    (roots : ∀ x ∈ S,centerFourthFactor t x=0)
    {a b c e : K}
    (relation : ∀ x ∈ S,(a+b*x)*centerFourthRead s x+(c+e*x)*centerFourthRead t x=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ e=0 := by
  let A := centerFourthMatrix s t
  let v : Fin 4 → K := ![(s-t)*a,(s-t)*b,a+c,b+e]
  let P : K[X] := ∑ i : Fin 4,monomial i.val ((A *ᵥ v) i)
  have deg : P.natDegree ≤ 3 := by
    dsimp only [P]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (by have e := i.isLt; omega)
  have eval (x : K) : P.eval x=∑ j : Fin 4,centerFourthEval s t x j*v j := by
    change (evalRingHom x) (∑ i : Fin 4,monomial i.val ((A *ᵥ v) i))=_
    rw [map_sum]
    change (∑ i : Fin 4,(monomial i.val ((A *ᵥ v) i)).eval x)=_
    simp only [eval_monomial,Matrix.mulVec_apply_eq_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold centerFourthEval
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (A i j*v j)*x^i.val=(A i j*x^i.val)*v j
    ring
  have v0 : v 0=(s-t)*a := rfl
  have v1 : v 1=(s-t)*b := rfl
  have v2 : v 2=a+c := rfl
  have v3 : v 3=b+e := rfl
  have van (x : K) (hx : x ∈ S) : P.eval x=0 := by
    have reads := center_fourth_actual_column_reads s t x (roots x hx)
    rw [eval,Fin.sum_univ_four,reads.1,reads.2.1,reads.2.2.1,reads.2.2.2,v0,v1,v2,v3]
    linear_combination relation x hx+(a+b*x)*center_fourth_diff_identity s t x
  have zero : P=0 := equal_poly_of_natDegree_lt_finite_grid S (by omega)
    (by rw [four,natDegree_zero]; decide) (fun x hx=>by rw [van x hx,eval_zero])
  have co (i : Fin 4) : P.coeff i.val=(A *ᵥ v) i := by
    fin_cases i <;> simp [P,Fin.sum_univ_four,coeff_monomial_apply]
  have Av : A *ᵥ v=0 := by
    funext i
    rw [←co i,zero,coeff_zero] <;> rfl
  have nv : v=0 := Matrix.eq_zero_of_mulVec_eq_zero (center_fourth_det_ne_zero h d) Av
  have aa := congrFun nv (0:Fin 4)
  have bb := congrFun nv (1:Fin 4)
  have ac := congrFun nv (2:Fin 4)
  have be := congrFun nv (3:Fin 4)
  change (s-t)*a=0 at aa
  change (s-t)*b=0 at bb
  change a+c=0 at ac
  change b+e=0 at be
  have a0 := (mul_eq_zero.mp aa).resolve_left (sub_ne_zero.mpr gap)
  have b0 := (mul_eq_zero.mp bb).resolve_left (sub_ne_zero.mpr gap)
  rw [a0,zero_add] at ac
  rw [b0,zero_add] at be
  exact ⟨a0,b0,ac,be⟩

#print axioms center_fourth_no_affine_relation
end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
