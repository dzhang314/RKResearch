module
public import ERK12QZeroReadingLinearity
public import ERK12QZeroConstantContactRows
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open Polynomial
open scoped BigOperators
noncomputable section

/-- Consequences of a denominator-cleared coefficient identity,
provided once for both actual read maps. -/
theorem scaled_read_three {p : Nat→ℝ} {K : Nat→Nat→ℝ} {d : ℝ}
    (span : ∀ i < 5,d*p i=p 2*K 0 i+p 3*K 1 i+p 4*K 2 i) (f : Nat→ℝ) :
    d*(∑ j∈Finset.range 5,p j*f j)=
      p 2*(∑ j∈Finset.range 5,K 0 j*f j)+p 3*(∑ j∈Finset.range 5,K 1 j*f j)+
      p 4*(∑ j∈Finset.range 5,K 2 j*f j) := by
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j jR
  calc
    _=(d*p j)*f j := by ring
    _=_ := by rw [span j (Finset.mem_range.mp jR)]; ring

theorem scaled_read_two {p : Nat→ℝ} {K : Nat→Nat→ℝ} {d : ℝ}
    (span : ∀ i < 5,d*p i=p 3*K 0 i+p 4*K 1 i) (f : Nat→ℝ) :
    (∑ j∈Finset.range 5,(p 3*K 0 j+p 4*K 1 j)*f j)=d*(∑ j∈Finset.range 5,p j*f j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j jR
  rw [←span j (Finset.mem_range.mp jR)]
  ring

theorem kernel_eval_three {p : Nat→ℝ} {K : Nat→Nat→ℝ} {d : ℝ}
    (span : ∀ i < 5,d*p i=p 2*K 0 i+p 3*K 1 i+p 4*K 2 i) (x : ℝ) :
    d*eval5 realOps p x=
      p 2*eval5 realOps (K 0) x+p 3*eval5 realOps (K 1) x+p 4*eval5 realOps (K 2) x := by
  simp only [eval5,real_sum_range]
  exact scaled_read_three span (fun j=>power realOps x j)

theorem kernel_primitive_three {p : Nat→ℝ} {K : Nat→Nat→ℝ} {d : ℝ}
    (span : ∀ i < 5,d*p i=p 2*K 0 i+p 3*K 1 i+p 4*K 2 i) (x : ℝ) :
    d*primitiveX5 realOps p x=
      p 2*primitiveX5 realOps (K 0) x+p 3*primitiveX5 realOps (K 1) x+
      p 4*primitiveX5 realOps (K 2) x := by
  simp only [primitiveX5,real_sum_range]
  exact scaled_read_three span (fun j=>firstRow realOps x j)

theorem kernel_eval_two {p : Nat→ℝ} {K : Nat→Nat→ℝ} {d : ℝ}
    (span : ∀ i < 5,d*p i=p 3*K 0 i+p 4*K 1 i) (x : ℝ) :
    eval5 realOps (fun j=>p 3*K 0 j+p 4*K 1 j) x=d*eval5 realOps p x := by
  simp only [eval5,real_sum_range]
  exact scaled_read_two span (fun j=>power realOps x j)

theorem kernel_primitive_two {p : Nat→ℝ} {K : Nat→Nat→ℝ} {d : ℝ}
    (span : ∀ i < 5,d*p i=p 3*K 0 i+p 4*K 1 i) (x : ℝ) :
    primitiveX5 realOps (fun j=>p 3*K 0 j+p 4*K 1 j) x=d*primitiveX5 realOps p x := by
  simp only [primitiveX5,real_sum_range]
  exact scaled_read_two span (fun j=>firstRow realOps x j)

theorem degree_one_paid_eval {L : ℝ[X]} (degree : L.natDegree ≤ 1) (x : ℝ) :
    L.eval x=L.eval 0+L.coeff 1*x := by
  have E := congrArg (fun P : ℝ[X]=>P.eval x) (eq_X_add_C_of_natDegree_le_one degree)
  rw [←coeff_zero_eq_eval_zero]
  simp only [eval_add,eval_mul,eval_C,eval_X] at E
  rw [E]
  ring

theorem degree_four_zero_of_five_coeffs {P : ℝ[X]} (degree : P.natDegree ≤ 4)
    (zero : ∀ i < 5,P.coeff i=0) : P=0 := by
  ext j
  rw [coeff_zero]
  by_cases h : j < 5
  · exact zero j h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem double_skip_inside (a d : Nat) (j : Fin 3) :
    skip a (skip d j.val) < 5 := by
  have small : j.val < 3 := j.isLt
  unfold skip
  split <;> split <;> omega

#print axioms kernel_primitive_three
#print axioms kernel_primitive_two
#print axioms degree_one_paid_eval

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
