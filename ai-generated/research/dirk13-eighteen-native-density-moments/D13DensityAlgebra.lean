module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The real DIRK13 density moment construction from the two exact
Jacobi zeros. This module is independent of the root realization,
sign isolation of the four added clocks and the physical tableau. -/
namespace RKResearch.Certified.Graded.DIRK13Density

open Polynomial
open scoped Matrix Polynomial

noncomputable section

abbrev P := ℝ[X]
abbrev V := Fin 5 → ℝ

/-- Real polynomial mass from zero to one; corresponds definitionally
to the existing algebraic mass in the pure DIRK11 construction. -/
def integral01 : P →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => LinearMap.mulLeft ℝ ((n+1 : ℕ) : ℝ)⁻¹

@[simp] theorem integral01_monomial (k : ℕ) (a : ℝ) :
    integral01 (monomial k a) = ((k+1 : ℕ) : ℝ)⁻¹ * a := by
  simp [integral01, Polynomial.sum_monomial_index]

@[simp] theorem integral01_pow (k : ℕ) :
    integral01 (X^k : P) = ((k+1 : ℕ) : ℝ)⁻¹ := by
  simpa only [integral01_monomial, mul_one, ← C_mul_X_pow_eq_monomial, C_1, one_mul] using
    (integral01_monomial k 1)

theorem by_monomials {L M : P →ₗ[ℝ] ℝ} {n : ℕ}
    (eq : ∀ k<n, L (X^k)=M (X^k)) (q : P) (hq : q.natDegree<n) : L q = M q := by
  rw [q.as_sum_range_C_mul_X_pow' hq, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← smul_eq_C_mul,map_smul,map_smul,eq _ (Finset.mem_range.mp hk)]

def quad {ι : Type*} [Fintype ι] (w t : ι → ℝ) : P →ₗ[ℝ] ℝ :=
  ∑ i, w i • Polynomial.leval (t i)

@[simp] theorem quad_apply {ι : Type*} [Fintype ι] (w t : ι → ℝ) (q : P) :
    quad w t q = ∑ i, w i*q.eval (t i) := by
  simp [quad,LinearMap.sum_apply]

def betaWeight : P := X*(1-X)

def beta (i : ℕ) : ℝ := ((i+2:ℕ):ℝ)⁻¹-((i+3:ℕ):ℝ)⁻¹

private theorem beta_term (a : ℝ) (i j : ℕ) :
    integral01 ((C a*X^i)*betaWeight*X^j) = a*beta (i+j) := by
  have eq : (C a*X^i)*betaWeight*X^j=C a*X^(i+j+1)-C a*X^(i+j+2) := by
    simp only [betaWeight,mul_sub,mul_one,sub_mul,pow_add,pow_one]
    ring
  rw [eq,map_sub,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
    integral01_monomial,integral01_monomial]
  unfold beta
  rw [show i+j+1+1=i+j+2 by omega,show i+j+2+1=i+j+3 by omega]
  ring

def betaMatrix : Matrix (Fin 5) (Fin 5) ℝ := fun i j => beta ((i:ℕ)+(j:ℕ))

def betaInv : Matrix (Fin 5) (Fin 5) ℝ :=
  !![630,-6720,22680,-30240,13860;
     -6720,81480,-294840,410760,-194040;
     22680,-294840,1116360,-1605240,776160;
     -30240,410760,-1605240,2363760,-1164240;
     13860,-194040,776160,-1164240,582120]

theorem beta_solve : betaMatrix*betaInv=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,betaInv,betaMatrix,beta]

def pOf {n : ℕ} (a : Fin n → ℝ) : P :=
  ∑ i, C (a i)*X^(i:ℕ)

def coeff (t ell : Fin 6 → ℝ) : V :=
  betaInv *ᵥ (fun j => ∑ i, ell i*(t i)^(j:ℕ))

def density (t ell : Fin 6 → ℝ) : P := pOf (coeff t ell)

theorem pOf_degree {n : ℕ} (a : Fin (n+1) → ℝ) : (pOf a).natDegree≤n := by
  unfold pOf
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := natDegree_mul_le_of_le (show (C (a i)).natDegree≤0 by simp)
    (show (X^(i:ℕ):P).natDegree≤n by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt)
  simpa only [zero_add] using h

private theorem pOf_coeff {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    (pOf a).coeff (j:ℕ)=a j := by
  simp only [pOf,finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ d
    rw [ite_eq_right (show (j:ℕ)≠(i:ℕ) from fun e=>d (Fin.ext e.symm))]
  · simp

theorem density_degree (t ell : Fin 6 → ℝ) : (density t ell).natDegree≤4 :=
  pOf_degree _

theorem density_coeff4 (t ell : Fin 6 → ℝ) : (density t ell).coeff 4=coeff t ell 4 :=
  pOf_coeff _ (4:Fin 5)

theorem density_beta (t ell : Fin 6 → ℝ) (j : Fin 5) :
    integral01 (density t ell*betaWeight*X^(j:ℕ)) = quad ell t (X^(j:ℕ)) := by
  let m : V := fun k=>∑ i, ell i*(t i)^(k:ℕ)
  have b : betaMatrix *ᵥ coeff t ell = m := by
    change betaMatrix *ᵥ (betaInv *ᵥ m)=m
    rw [Matrix.mulVec_mulVec,beta_solve,Matrix.one_mulVec]
  simp only [density,pOf,Finset.sum_mul,map_sum,beta_term,quad_apply,
    eval_pow,eval_X]
  have e := congrFun b j
  change (∑ i : Fin 5, beta ((j:ℕ)+(i:ℕ))*coeff t ell i) = ∑ i : Fin 6, ell i*(t i)^(j:ℕ) at e
  rw [←e]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm]
  ring

def j5c : Fin 6 → ℝ := ![-6,120,-720,1800,-1980,792]
def j6c : Fin 7 → ℝ := ![7,-189,1575,-5775,10395,-9009,3003]
def j7c : Fin 8 → ℝ := ![-8,280,-3080,15400,-40040,56056,-40040,11440]

def jac5 : P := pOf j5c
def jac6 : P := pOf j6c
def jac7 : P := pOf j7c

theorem jac5_degree : jac5.natDegree≤5 := pOf_degree _
theorem jac6_degree : jac6.natDegree≤6 := pOf_degree _
theorem jac7_degree : jac7.natDegree≤7 := pOf_degree _

theorem jac5_top : jac5.coeff 5=792 := by
  change (pOf j5c).coeff ((5:Fin 6):ℕ)=792
  rw [pOf_coeff]
  rfl
theorem jac6_top : jac6.coeff 6=3003 := by
  change (pOf j6c).coeff ((6:Fin 7):ℕ)=3003
  rw [pOf_coeff]
  rfl
theorem jac7_top : jac7.coeff 7=11440 := by
  change (pOf j7c).coeff ((7:Fin 8):ℕ)=11440
  rw [pOf_coeff]
  rfl

private theorem jac5_low (j : Fin 5) : integral01 (jac5*betaWeight*X^(j:ℕ))=0 := by
  simp only [jac5,pOf,Finset.sum_mul,map_sum,beta_term]
  fin_cases j <;> norm_num [j5c,beta,Fin.sum_univ_succ]
private theorem jac6_low (j : Fin 5) : integral01 (jac6*betaWeight*X^(j:ℕ))=0 := by
  simp only [jac6,pOf,Finset.sum_mul,map_sum,beta_term]
  fin_cases j <;> norm_num [j6c,beta,Fin.sum_univ_succ]
private theorem jac7_low (j : Fin 5) : integral01 (jac7*betaWeight*X^(j:ℕ))=0 := by
  simp only [jac7,pOf,Finset.sum_mul,map_sum,beta_term]
  fin_cases j <;> norm_num [j7c,beta,Fin.sum_univ_succ]

def densMoment (p : P) : P →ₗ[ℝ] ℝ where
  toFun q := integral01 (p*betaWeight*q)
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp [mul_smul_comm]

@[simp] theorem densMoment_apply (p q : P) : densMoment p q=integral01 (p*betaWeight*q) := rfl

theorem jacobi_orthogonal {q : P} (d : q.natDegree≤4) :
    densMoment jac5 q=0 ∧ densMoment jac6 q=0 ∧ densMoment jac7 q=0 := by
  have d' : q.natDegree<5 := Nat.lt_succ_of_le d
  exact ⟨by_monomials (L:=densMoment jac5) (M:=0) (fun k hk=>jac5_low ⟨k,hk⟩) q d',
    by_monomials (L:=densMoment jac6) (M:=0) (fun k hk=>jac6_low ⟨k,hk⟩) q d',
    by_monomials (L:=densMoment jac7) (M:=0) (fun k hk=>jac7_low ⟨k,hk⟩) q d'⟩

private theorem dens_comm (p q : P) : densMoment p q=densMoment q p := by
  simp only [densMoment_apply]
  congr 1
  ring

private theorem drop_top {p q : P} {n : ℕ} (pn : p.natDegree≤n+1)
    (qn : q.natDegree≤n+1) (top : q.coeff (n+1)≠0) :
    (p-(p.coeff (n+1)/q.coeff (n+1)) • q).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h : n+1≤k := by omega
  rcases eq_or_lt_of_le h with eq|gt
  · subst k
    simp only [coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    rw [div_mul_cancel₀ _ top,sub_self]
  · rw [coeff_sub,AddMonoidAlgebra.coeff_smul_apply,coeff_eq_zero_of_natDegree_lt (pn.trans_lt gt),
        coeff_eq_zero_of_natDegree_lt (qn.trans_lt gt),smul_zero,sub_zero]

/-- The two actual Jacobi moments pay the density identity through
degree six, not through degree seven. -/
theorem density_through_six (t ell : Fin 6 → ℝ) (z5 : quad ell t jac5=0)
    (z6 : quad ell t jac6=0) (q : P) (d : q.natDegree≤6) :
    densMoment (density t ell) q=quad ell t q := by
  let T := density t ell
  let A := densMoment T
  let B := quad ell t
  have ⟨o5,o6,_⟩ := jacobi_orthogonal (density_degree t ell)
  have a5 : A jac5=0 := by rw [show A jac5=densMoment jac5 T from dens_comm _ _, o5]
  have a6 : A jac6=0 := by rw [show A jac6=densMoment jac6 T from dens_comm _ _, o6]
  let s6 := q.coeff 6/jac6.coeff 6
  let q5 := q-s6 • jac6
  have q5d : q5.natDegree≤5 := drop_top d jac6_degree (by rw [jac6_top]; norm_num)
  let s5 := q5.coeff 5/jac5.coeff 5
  let q4 := q5-s5 • jac5
  have q4d : q4.natDegree≤4 := drop_top q5d jac5_degree (by rw [jac5_top]; norm_num)
  have paid : A q4=B q4 := by_monomials (fun k hk => density_beta t ell ⟨k,hk⟩)
      q4 (Nat.lt_succ_of_le q4d)
  change A (q-s6 • jac6-s5 • jac5)=B (q-s6 • jac6-s5 • jac5) at paid
  have b5 : B jac5=0 := z5
  have b6 : B jac6=0 := z6
  simpa only [map_sub,map_smul,a5,a6,b5,b6,smul_zero,sub_zero] using paid

/-- The next moment is the exact analytic bush scalar. The cancellation
works for signed prescribed masses and does not use any of the four
density-root bracket choices. -/
theorem density_seventh_gap (t ell : Fin 6 → ℝ) (z5 : quad ell t jac5=0)
    (z6 : quad ell t jac6=0) (q : P) (d : q.natDegree≤7) (q7 : q.coeff 7=1) :
    densMoment (density t ell) q - quad ell t q = -quad ell t jac7/11440 := by
  let T := density t ell
  let R := q-((1:ℝ)/11440) • jac7
  have rd : R.natDegree≤6 := by
    have e := drop_top (n:=6) d jac7_degree (by rw [jac7_top]; norm_num)
    change (q-(q.coeff 7/jac7.coeff 7) • jac7).natDegree≤6 at e
    rw [q7,jac7_top] at e
    exact e
  have p := density_through_six t ell z5 z6 R rd
  change densMoment T (q-((1:ℝ)/11440) • jac7)=_ at p
  have o7 := (jacobi_orthogonal (density_degree t ell)).2.2
  rw [map_sub,map_smul,dens_comm T jac7,o7,smul_zero,sub_zero] at p
  unfold R at p
  rw [map_sub,map_smul] at p
  simp only [smul_eq_mul] at p
  linear_combination p

#print axioms density_through_six
#print axioms density_seventh_gap

end
end RKResearch.Certified.Graded.DIRK13Density
