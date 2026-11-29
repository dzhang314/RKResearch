module

public import RKCert.ReviewedNative.DIRK11JacobiQuadrature
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Algebraic integration by parts and bounded monic division for the two
extra D360 ghost moments. The field-specific cofactor branch is separate. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Coefficient-level anchored antiderivative with zero constant term. -/
noncomputable def primitive : K[X] →ₗ[K] K[X] :=
  Polynomial.lsum fun n => monomial (n+1) ∘ₗ LinearMap.mulLeft K (((n+1 : ℕ):K)⁻¹)

omit [CharZero K] in
@[simp] theorem primitive_monomial (k : ℕ) (a : K) :
    primitive (monomial k a) = monomial (k+1) ((((k+1 : ℕ):K)⁻¹)*a) := by
  simp [primitive, Polynomial.sum_monomial_index]

theorem derivative_primitive (f : K[X]) : derivative (primitive f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a =>
    rw [primitive_monomial,derivative_monomial]
    simp only [Nat.add_sub_cancel]
    congr 1
    have ne : ((n+1 : ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp

omit [CharZero K] in
theorem primitive_at_zero (f : K[X]) : (primitive f).eval 0=0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a => simp [eval_monomial]

theorem primitive_degree_le (f : K[X]) : (primitive f).natDegree ≤ f.natDegree+1 := by
  nth_rewrite 1 [f.as_sum_range']
  · simp only [map_sum,primitive_monomial]
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have h : k < f.natDegree+1 := Finset.mem_range.mp hk
    exact (natDegree_monomial_le _).trans (by omega)
  · omega

/-- Antiderivatives with equal derivative differ by a constant. -/
theorem derivative_sub_const (f : K[X]) : primitive (derivative f)=f-C (f.eval 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq,eval_add]
    abel
  | monomial n a =>
    cases n with
    | zero => simp [←C_mul_X_pow_eq_monomial]
    | succ n =>
      rw [derivative_monomial]
      simp only [Nat.succ_sub_one,primitive_monomial,eval_monomial,zero_pow (Nat.succ_ne_zero n),
        mul_zero,C_0,sub_zero]
      congr 1
      have ne : ((n+1 : ℕ):K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp

omit [CharZero K] in
theorem integral01_eq_primitive (f : K[X]) : integral01 f=(primitive f).eval 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial k a => simp [eval_monomial]

theorem integral01_derivative (f : K[X]) :
    integral01 (derivative f)=f.eval 1-f.eval 0 := by
  rw [integral01_eq_primitive,derivative_sub_const,eval_sub,eval_C]

theorem by_parts (f g : K[X]) :
    integral01 (f*derivative g) =
        f.eval 1*g.eval 1-f.eval 0*g.eval 0-integral01 (derivative f*g) := by
  have h := integral01_derivative (f*g)
  rw [derivative_mul,map_add,eval_mul,eval_mul] at h
  rw [add_comm] at h
  exact eq_sub_of_add_eq h

/-- Anchored Radau orthogonality of X(10X²−12X+3). These two exact
reads are the only small integrals needed for the ghost extension. -/
theorem radauOrthogonal (q : K[X]) (hq : q.natDegree<2) :
    integral01 (X*(C 10*X^2-C 12*X+C 3)*q)=0 := by
  have H (k : Fin 2) : integral01 (X*(C 10*X^2-C 12*X+C 3)*X^(k:ℕ) : K[X])=0 := by
    have e (k : ℕ) : (X*(C 10*X^2-C 12*X+C 3)*X^k : K[X])
        = C 10*X^(k+3)-C 12*X^(k+2)+C 3*X^(k+1) := by
      simp only [pow_add, pow_one]
      ring
    rw [e,map_add,map_sub,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
    fin_cases k <;> norm_num
  let D : K[X] →ₗ[K] K[X] :=
    { toFun := fun u => (X*(C 10*X^2-C 12*X+C 3))*u
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := by simp }
  exact by_monomials (L:=integral01.comp D) (M:=0) (fun k hk => H ⟨k,hk⟩) q hq

omit [CharZero K] in
/-- Once the constant and linear quotient moments of a six-node
annihilator vanish, all eight ghost moments follow. The two quotient
moments are exactly the ones paid by anchored Radau and integration by
parts in the D360 construction. -/
theorem ghost_eight_of_quotients {ι : Type*} [Fintype ι] (g t : ι → K)
    (Ω : K[X]) (mon : Ω.Monic) (deg : Ω.natDegree=6)
    (small : ∀ k<6, quad g t (X^k)=0)
    (big : ∀ k<2, quad g t (Ω*X^k)=0) (q : K[X]) (hq : q.natDegree≤7) :
    quad g t q=0 := by
  let a := q /ₘ Ω
  let b := q %ₘ Ω
  have h : b+Ω*a=q := modByMonic_add_div _ _
  have hb : b.natDegree<6 := by
    rw [←deg]
    exact natDegree_modByMonic_lt _ mon (by intro h; simp [h] at deg)
  have ha : a.natDegree<2 := by
    change (q /ₘ Ω).natDegree<2
    rw [natDegree_divByMonic _ mon,deg]
    omega
  have sb := by_monomials (L:=quad g t) (M:=0) small b hb
  let D : K[X] →ₗ[K] K[X] :=
    { toFun := fun u => Ω*u
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := by simp }
  have sa := by_monomials (L:=(quad g t).comp D) (M:=0) big a ha
  change quad g t (Ω*a)=0 at sa
  change quad g t b=0 at sb
  rw [←h,map_add,sb,sa,add_zero]

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.ghost_eight_of_quotients
