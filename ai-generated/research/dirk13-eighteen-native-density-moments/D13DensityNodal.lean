module

public import D13DensityAlgebra
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact scalar quadrature and next-bush defect from the quartic
density factorization, without sign restrictions on the cardinal
weights or dependence on any physical matrix tap. -/
namespace RKResearch.Certified.Graded.DIRK13Density

open Polynomial
open scoped Polynomial Matrix

noncomputable section

private theorem integral01_derivative (p : P) : integral01 p.derivative=p.eval 1-p.eval 0 := by
  let A := integral01.comp (derivative (R:=ℝ))
  let B := leval (1:ℝ)-leval 0
  have h (k : ℕ) : A (X^k)=B (X^k) := by
    change integral01 (derivative (X^k))=(X^k:P).eval 1-(X^k:P).eval 0
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_X_pow_succ,C_mul_X_pow_eq_monomial,integral01_monomial]
      have nz : (((k+1:ℕ):ℝ))≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simp only [eval_pow,eval_X,one_pow,zero_pow (Nat.succ_ne_zero k),sub_zero]
      have cast : (k:ℝ)+1=((k+1:ℕ):ℝ) := by simp
      rw [cast,inv_mul_cancel₀ nz]
  exact by_monomials (L:=A) (M:=B) (n:=p.natDegree+1) (fun k _=>h k) p (Nat.lt_succ_self _)

theorem integral01_reflected (k : ℕ) :
    integral01 ((1-X)^k : P)=((k+1:ℕ):ℝ)⁻¹ := by
  let q : P := (1-X)^(k+1)
  have d : q.derivative=C (-((k+1:ℕ):ℝ)) * (1-X)^k := by
    simp only [q,derivative_pow,derivative_sub,derivative_X,derivative_one,zero_sub,
      Nat.add_sub_cancel,map_neg,mul_neg,mul_one,neg_mul]
  have e := integral01_derivative q
  rw [d,←smul_eq_C_mul,map_smul,smul_eq_mul] at e
  have zero : q.eval 0=1 := by simp [q]
  have one : q.eval 1=0 := by simp [q]
  rw [zero,one,zero_sub] at e
  have nz : ((k+1:ℕ):ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  apply mul_left_cancel₀ (neg_ne_zero.mpr nz)
  simpa only [neg_mul,mul_inv_cancel₀ nz] using e

def hull (t : Fin n → ℝ) : P := Lagrange.nodal Finset.univ t

theorem hull_monic (t : Fin n → ℝ) : (hull t).Monic := Lagrange.nodal_monic

theorem hull_degree (t : Fin n → ℝ) : (hull t).natDegree=n := by
  simp [hull,Lagrange.natDegree_nodal]

theorem hull_at_site (t : Fin n → ℝ) (i : Fin n) : (hull t).eval (t i)=0 :=
  Lagrange.eval_nodal_at_node (Finset.mem_univ i)

def cardWeight (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  integral01 (Lagrange.basis Finset.univ t i)

private theorem card_small (t : Fin n → ℝ) (ts : Function.Injective t)
    (p : P) (d : p.natDegree<n) : quad (cardWeight t) t p=integral01 p := by
  have dp : p.degree<((Finset.univ:Finset (Fin n)).card:WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast d)
  have it := Lagrange.eq_interpolate (f:=p) ts.injOn dp
  rw [quad_apply]
  conv_rhs => rw [it]
  rw [Lagrange.interpolate_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul,cardWeight,mul_comm]

private theorem quad_hull {t : Fin n → ℝ} (w : Fin n → ℝ) (q : P) :
    quad w t (hull t*q)=0 := by
  rw [quad_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [hull_at_site t i]

theorem card_at_degree (t : Fin 12 → ℝ) (ts : Function.Injective t)
    (zero : integral01 (hull t)=0) (p : P) (d : p.natDegree≤12) :
    quad (cardWeight t) t p=integral01 p := by
  let Q := p /ₘ hull t
  let M := p %ₘ hull t
  have idp : M+hull t*Q=p := modByMonic_add_div _ _
  have Md : M.natDegree<12 := by
    rw [←hull_degree t]
    have notOne : hull t≠1 := by
      intro h
      have e := hull_degree t
      rw [h,natDegree_one] at e
      omega
    exact natDegree_modByMonic_lt _ (hull_monic t) notOne
  have Qd : Q.natDegree≤0 := by
    change (p /ₘ hull t).natDegree≤0
    rw [natDegree_divByMonic _ (hull_monic t),hull_degree]
    omega
  have zh : integral01 (hull t*Q)=0 := by
    rw [eq_C_of_natDegree_le_zero Qd,mul_comm,←smul_eq_C_mul,map_smul,zero,smul_zero]
  rw [←idp,map_add,map_add,card_small t ts M Md,quad_hull,zh]

/-- Once the real density roots have provided the literal factorization,
the scalar hull mass and next weighted moment are automatic. -/
theorem analytic_scalar_from_density
    (t ell : Fin 6 → ℝ) (z5 : quad ell t jac5=0) (z6 : quad ell t jac6=0)
    (x : Fin 12 → ℝ) (xn : Function.Injective x) (gamma : ℝ) (gn : gamma≠0)
    (shape : hull x=C gamma⁻¹*(X*(X-1)*hull t*density t ell)) :
    (∀ p : P,p.natDegree≤12 → quad (cardWeight x) x p=integral01 p) ∧
    integral01 (X*hull x)=quad ell t jac7/(11440*gamma) := by
  have h0 := density_through_six t ell z5 z6 (hull t) (hull_degree t).le
  rw [show quad ell t (hull t)=0 by simpa using quad_hull ell (1:P)] at h0
  have z : integral01 (hull x)=0 := by
    rw [shape]
    have e : X*(X-1)*hull t*density t ell= -(density t ell*betaWeight*hull t) := by
      rw [betaWeight]
      ring
    rw [e,←smul_eq_C_mul,map_smul,map_neg,←densMoment_apply,h0,neg_zero,smul_zero]
  refine ⟨fun p pd=>card_at_degree x xn z p pd,?_⟩
  have mon : (X*hull t).Monic := monic_X.mul (hull_monic t)
  have deg : (X*hull t).natDegree=7 := by
    rw [natDegree_mul monic_X.ne_zero (hull_monic t).ne_zero,natDegree_X,hull_degree]
  have top : (X*hull t).coeff 7=1 := by rw [←deg,←leadingCoeff,mon]
  have e := density_seventh_gap t ell z5 z6 (X*hull t) deg.le top
  have eq : quad ell t (X*hull t)=0 := by
    rw [mul_comm]
    exact quad_hull ell X
  rw [eq,sub_zero] at e
  have split : X*(C gamma⁻¹*(X*(X-1)*hull t*density t ell))=
      C gamma⁻¹ * -(density t ell*betaWeight*(X*hull t)) := by
    rw [betaWeight]
    ring
  rw [shape,split,←smul_eq_C_mul,map_smul,map_neg,←densMoment_apply,e,smul_eq_mul]
  field_simp <;> ring

/-- The normalized first failed scalar order depends only on the paid
density polynomial, not the placement of its four isolated roots. -/
theorem order14_scalar_from_density
    (t ell : Fin 6 → ℝ) (z5 : quad ell t jac5=0) (z6 : quad ell t jac6=0)
    (x : Fin 12 → ℝ) (xn : Function.Injective x) (gamma : ℝ) (gn : gamma≠0)
    (shape : hull x=C gamma⁻¹*(X*(X-1)*hull t*density t ell)) :
    14*quad (cardWeight x) x ((1-X)^13)-1=14*quad ell t jac7/(11440*gamma) := by
  obtain ⟨pure,head⟩ := analytic_scalar_from_density t ell z5 z6 x xn gamma gn shape
  let p : P := (1-X)^13
  have reflectForm : (1-X:P)= -(X-C 1) := by simp
  have pd : p.natDegree=13 := by
    change ((1-X:P)^13).natDegree=13
    rw [reflectForm,natDegree_pow,natDegree_neg,natDegree_X_sub_C]
  have tp : p.coeff 13=(-1:ℝ) := by
    rw [←pd,←leadingCoeff]
    change ((1-X:P)^13).leadingCoeff=(-1:ℝ)
    rw [reflectForm,leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_X_sub_C]
    norm_num
  have hd : (hull x*X).natDegree≤13 :=
    natDegree_mul_le.trans (by rw [hull_degree,natDegree_X])
  have dg : (p+hull x*X).natDegree≤13 := natDegree_add_le_of_le pd.le hd
  have hxTop : (hull x).coeff 12=1 := by
    calc
      _=(hull x).coeff (hull x).natDegree := by rw [hull_degree]
      _=1 := hull_monic x
  have top : (p+hull x*X).coeff 13=0 := by
    rw [coeff_add,tp,show (13:ℕ)=12+1 from rfl,←pow_one X,coeff_mul_X_pow,hxTop]
    norm_num
  have dl : (p+hull x*X).natDegree≤12 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j h
    by_cases hj : j=13
    · simpa only [hj] using top
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have lh := pure (p+hull x*X) dl
  have ip : integral01 p=(1:ℝ)/14 := by
    unfold p
    rw [integral01_reflected]
    norm_num
  rw [map_add,map_add,quad_hull,add_zero,ip,mul_comm (hull x) X,head] at lh
  change 14*quad (cardWeight x) x p-1=_
  linear_combination 14*lh

#print axioms card_at_degree
#print axioms analytic_scalar_from_density
#print axioms order14_scalar_from_density

end
end RKResearch.Certified.Graded.DIRK13Density
