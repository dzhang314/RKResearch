module
public import RKCert.ReviewedNative.MidpointTableauBridge
public import RKCert.ReviewedNative.ExtrapolationPrincipalMoment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.MidpointInverseSquare
open Polynomial MidpointTreeProfile
variable {K : Type*} [Field K] [CharZero K]

theorem parity_coeff_zero {n i : ℕ} {f : K[X]}
    (h : Shape n f) (hi : i≤n) (hp : (n-i)%2=1) : f.coeff i=0 := by
  have he := congrArg (fun p : K[X]=>p.coeff i) h.2.2
  rw [show (-X:K[X])=C (-1)*X by simp,comp_C_mul_X_coeff,coeff_C_mul] at he
  have hn : n=i+(n-i) := by omega
  have hs : (-1:K)^(n-i) = -1 := by
    have hnum : n-i=2*((n-i)/2)+1 := by omega
    rw [hnum,pow_succ,pow_mul]
    simp
  rw [hn,pow_add,hs] at he
  have hzero : f.coeff i*(-1:K)^i=0 := by linear_combination he/2
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (by simp))

noncomputable def inverseSquare (n : ℕ) (f : K[X]) : K[X] :=
  ∑ i ∈ Finset.range n, if (n-(i+1))%2=0 then monomial ((n-(i+1))/2) (f.coeff (i+1)) else 0

theorem inverseSquare_degree {n : ℕ} (f : K[X]) :
    (inverseSquare n f).natDegree ≤ (n-1)/2 := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [inverseSquare,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · rw [coeff_monomial]
    have hne : (n-(i+1))/2≠k := by omega
    simp [hne]
  · simp

theorem inverseSquare_const {n : ℕ} {f : K[X]} (hn : 0<n) (h : Shape n f) :
    (inverseSquare n f).eval 0=1 := by
  classical
  rw [← coeff_zero_eq_eval_zero]
  simp only [inverseSquare,finsetSum_coeff]
  rw [Finset.sum_eq_single (n-1)]
  · rw [show n-1+1=n by omega]
    simp [h.2.1]
  · intro i hi hne
    have hil := Finset.mem_range.mp hi
    split_ifs with hp
    · have hh : (n-(i+1))/2≠0 := by omega
      simp [coeff_monomial,hh]
    · simp
  · simp [hn]


theorem inverseSquare_eval {n : ℕ} {f : K[X]} (h : Shape n f)
    (hz : f.eval 0=0) (x : K) (hx : x≠0) :
    (inverseSquare n f).eval (x⁻¹^2) = x⁻¹^n*f.eval x := by
  classical
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.1),Finset.sum_range_succ']
  simp only [pow_zero,mul_one,coeff_zero_eq_eval_zero,hz,add_zero,zero_add,Finset.mul_sum]
  simp only [inverseSquare,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i+1≤n := by have := Finset.mem_range.mp hi; omega
  split_ifs with hp
  · simp only [eval_monomial]
    have hn : n=i+1+2*((n-(i+1))/2) := by omega
    rw [show (x⁻¹^2)^((n-(i+1))/2) = x⁻¹^(2*((n-(i+1))/2)) by rw [pow_mul]]
    calc
      _ = (x⁻¹^(i+1)*x^(i+1))*(f.coeff (i+1)*x⁻¹^(2*((n-(i+1))/2))) := by
        rw [← mul_pow,inv_mul_cancel₀ hx,one_pow,one_mul]
      _ = x⁻¹^n*(f.coeff (i+1)*x^(i+1)) := by
        rw [show x⁻¹^n=x⁻¹^(i+1)*x⁻¹^(2*((n-(i+1))/2)) by rw [← pow_add,← hn]]
        ring
  · simp [parity_coeff_zero h hin (by omega : (n-(i+1))%2=1)]


open RKResearch FiniteRootedTree MidpointTableauBridge
open scoped Matrix

/-- All normalized elementary weights of the actual tableau are
polynomials in the inverse square of the even substep count. -/
theorem tableau_profile (t : FiniteRootedTree) :
    ∃ P : K[X], P.natDegree≤((t.order:ℕ)-1)/2 ∧ P.eval 0=1 ∧
      ∀ j : ℕ, 0<j → (t.factorial:K)*(b (2*j) ⬝ᵥ Φ t (A (2*j))) =
        P.eval ((((2*j:ℕ):K)⁻¹)^2) := by
  obtain ⟨f,hf,hz,he⟩ := endpoint_profile (K:=K) t
  refine ⟨inverseSquare _ f,inverseSquare_degree f,inverseSquare_const t.order.pos hf,?_⟩
  intro j hj
  rw [elementary_weight,he j hj,inverseSquare_eval hf hz]
  exact_mod_cast (show 2*j ≠ 0 by omega)


/-- A grid-independent principal coefficient and the exact product
law for all signed normalized tree defects. -/
theorem grid_error (m : ℕ) (hm : 0<m) (t : FiniteRootedTree)
    (ht : (t.order:ℕ)≤2*m+1) :
    ∃ q : K, ((t.order:ℕ)≤2*m → q=0) ∧
      ∀ (j : Fin m→ℕ) (w : Fin m→K), (∀ i,0<j i) →
      (∀ k<m, ∑ i, w i*(((2*j i:ℕ):K)⁻¹^2)^k=if k=0 then 1 else 0) →
      (∑ i, w i*((t.factorial:K)*(b (2*j i) ⬝ᵥ Φ t (A (2*j i)))))-1 =
        -(∏ i,-(((2*j i:ℕ):K)⁻¹^2))*q := by
  obtain ⟨P,hP,hP0,hval⟩ := tableau_profile (K:=K) t
  refine ⟨P.coeff m,fun h=>coeff_eq_zero_of_natDegree_lt (by omega),?_⟩
  intro j w hj hw
  have he (i : Fin m) := hval (j i) (hj i)
  simp_rw [he]
  rw [← hP0]
  exact ExtrapolationPrincipalMoment.polynomial_error m hm _ _ P (by omega) hw

end RKResearch.Certified.MidpointInverseSquare
