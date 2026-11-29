module

public import RKCert.ReviewedNative.DIRK11GhostMoments
public import RKCert.ReviewedNative.DIRK11RealJacobiPencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual order-twelve normalized bush defect is already forced
by the seven pure clocks. This does not assume any entries of A besides
its row sums. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi

open Polynomial
open scoped Polynomial Matrix
variable {K : Type*} [Field K] [CharZero K]

private theorem weighted_term (a : K) (i : ℕ) :
    integral01 ((C a * X^i) * weight * X^4) =
      a*(((i+6:ℕ):K)⁻¹-((i+7:ℕ):K)⁻¹) := by
  have e : (C a*X^i)*(weight : K[X])*X^4 =
      C a*X^(i+5)-C a*X^(i+6) := by
    rw [weight]
    simp only [pow_add,mul_sub,sub_mul]
    ring
  rw [e,map_sub,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
    integral01_monomial,integral01_monomial]
  ring

theorem J4_last_integral : integral01 ((J4 : K[X])*weight*X^4)=(1:K)/13860 := by
  simp only [J4,Finset.sum_mul,map_sum,weighted_term]
  norm_num [coeff4,Fin.sum_univ_succ]

theorem J5_last_integral : integral01 ((J5 : K[X])*weight*X^4)=0 := by
  simp only [J5,Finset.sum_mul,map_sum,weighted_term]
  norm_num [coeff5,Fin.sum_univ_succ]

omit [CharZero K] in
private theorem J4_le : (J4 : K[X]).natDegree≤4 := by
  unfold J4
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have := i.isLt; omega))

omit [CharZero K] in
private theorem J5_le : (J5 : K[X]).natDegree≤5 := by
  unfold J5
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _ |>.trans (by have := i.isLt; omega))

omit [CharZero K] in
private theorem J5_top : (J5 : K[X]).coeff 5 = 132 := by
  norm_num [J5,Polynomial.finsetSum_coeff, coeff5,Fin.sum_univ_succ,
    coeff_C_mul_X_pow,Polynomial.coeff_one,Polynomial.coeff_X]

private theorem pencil_lead (z : K) (jn : (J4:K[X]).eval z≠0) :
    (pencil z).leadingCoeff = 132*J4.eval z := by
  have d : (pencil z).natDegree≤5 := natDegree_sub_le_of_le
    ((natDegree_C_mul_le _ _).trans J5_le)
    ((natDegree_C_mul_le _ _).trans (J4_le.trans (by decide : 4≤5)))
  have c : (pencil z).coeff 5 = 132*J4.eval z := by
    rw [pencil,coeff_sub,coeff_C_mul,coeff_C_mul,J5_top,coeff_eq_zero_of_natDegree_lt (J4_le.trans_lt (by decide)),mul_zero,sub_zero]
    ring
  have nz : (pencil z).coeff 5≠0 := by rw [c]; exact mul_ne_zero (by norm_num) jn
  unfold leadingCoeff
  rw [le_antisymm d (le_natDegree_of_ne_zero nz),c]

theorem integral_reverse_eleven :
    integral01 ((1-X)^11 : K[X])=(1:K)/12 := by
  let f : K[X] := (1-X)^12
  have d : derivative f = C (-12:K)*(1-X)^11 := by
    simp only [f,derivative_pow,derivative_sub,derivative_one,derivative_X,zero_sub]
    norm_num [map_neg]
  have h := integral01_derivative f
  rw [d,←smul_eq_C_mul,map_smul,smul_eq_mul] at h
  have e₀ : f.eval 0=1 := by simp [f]
  have e₁ : f.eval 1=0 := by simp [f]
  rw [e₀,e₁] at h
  calc
    _ = (-12:K)⁻¹*((-12:K)*integral01 ((1-X)^11)) := by field_simp
    _ = _ := by rw [h]; norm_num

/-- The explicitly nonzero first failed weighted order, in the native
clock convention c=1-t. No positivity of the seven weights is used. -/
theorem next_bush_defect {ι : Type*} [Fintype ι] (b t : ι→K) (z s : K)
    (P : K[X]) (pm : P.Monic) (pd : P.natDegree=7)
    (hp : P=C s*weight*pencil z) (jn : (J4:K[X]).eval z≠0)
    (vanish : ∀ i, b i=0 ∨ P.eval (t i)=0)
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q) :
    12*quad b t ((1-X)^11)-1 = J5.eval z/(152460 * J4.eval z) := by
  let f : K[X] := (1-X)^11
  have w : (weight : K[X]).leadingCoeff = -1 := by
    have e : (weight : K[X])= -(X*(X-C 1)) := by unfold weight; simp; ring
    rw [e,leadingCoeff_neg,leadingCoeff_mul,leadingCoeff_X,leadingCoeff_X_sub_C,mul_one]
  have scaleEq : 1=s*(-1)*(132*J4.eval z) := by
    have H := congrArg (fun u : K[X] => u.leadingCoeff) hp
    rw [pm,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,w,pencil_lead _ jn] at H
    exact H
  have e : (1-X : K[X])= -(X-C 1) := by simp
  have degf : f.natDegree=11 := by
    change ((1-X : K[X])^11).natDegree=11
    rw [natDegree_pow,e,natDegree_neg,natDegree_X_sub_C]
  have cf : f.coeff 11 = -1 := by
    rw [←degf,←leadingCoeff]
    change ((1-X : K[X])^11).leadingCoeff=-1
    rw [leadingCoeff_pow,e,leadingCoeff_neg,leadingCoeff_X_sub_C]
    norm_num
  have dp : (P*X^4).natDegree≤11 := natDegree_mul_le.trans (by
    rw [pd,show ((X:K[X])^4).natDegree=4 from natDegree_X_pow 4])
  have degboth : (f+P*X^4).natDegree≤11 := natDegree_add_le_of_le degf.le dp
  have top : (f+P*X^4).coeff 11=0 := by
    rw [coeff_add,cf,show (11:ℕ)=7+4 from rfl,coeff_mul_X_pow,←pd,←leadingCoeff,pm]
    simp
  have db : (f+P*X^4).natDegree≤10 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases h : n=11
    · simpa [h] using top
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have quadP : quad b t (P*X^4)=0 := by
    rw [quad_apply]
    apply Finset.sum_eq_zero
    intro i _
    rcases vanish i with h | h <;> simp [h]
  have hp4 : integral01 (P*X^4) = -s * J5.eval z / 13860 := by
    rw [hp,pencil]
    have E : C s*weight*(C ((J4:K[X]).eval z)*J5-C ((J5:K[X]).eval z)*J4)*X^4 =
        C (s*J4.eval z)*(J5*weight*X^4)-C (s*J5.eval z)*(J4*weight*X^4) := by
      rw [C_mul,C_mul]; ring
    rw [E,map_sub,←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul,
      J5_last_integral,J4_last_integral,smul_eq_mul,smul_eq_mul]
    ring
  have sum := pure _ db
  rw [map_add,map_add,quadP,add_zero,show integral01 f=(1:K)/12 from integral_reverse_eleven,hp4] at sum
  change 12*quad b t f-1 = _
  rw [sum]
  have scaleEq' : s*(132*J4.eval z) = -1 := by
    rw [show s*(132*J4.eval z)=-(s*(-1)*(132*J4.eval z)) by ring,←scaleEq]
  apply (eq_div_iff (mul_ne_zero (by norm_num : (152460:K)≠0) jn)).mpr
  calc
    _ = -(s*(132*J4.eval z))*J5.eval z := by ring
    _ = _ := by rw [scaleEq']; ring

/-- The native tableau cannot have order twelve when both exact Jacobi
values are nonzero at its selected clock. -/
theorem no_native_order_twelve {ι : Type*} [Fintype ι] (A : Matrix ι ι K)
    (b t : ι→K) (z s : K) (P : K[X]) (pm : P.Monic) (pd : P.natDegree=7)
    (hp : P=C s*weight*pencil z)
    (jn : (J4:K[X]).eval z≠0) (jp : (J5:K[X]).eval z≠0)
    (vanish : ∀ i, b i=0 ∨ P.eval (t i)=0)
    (pure : ∀ q : K[X], q.natDegree≤10 → quad b t q=integral01 q)
    (clock : ∀ i, nodes A i = 1-t i) :
    ¬ HasOrder 12 A b := by
  intro H
  have bx := H.bushy_moment 11 (by decide)
  have E : quad b t ((1-X)^11)=stageMass b (A *ᵥ 1) 11 := by
    rw [quad_apply,show stageMass b (A *ᵥ 1) 11 = b ⬝ᵥ (nodes A)^11 from rfl]
    simp only [dotProduct,Pi.pow_apply,clock,eval_pow,eval_sub,eval_one,eval_X]
  have d := next_bush_defect b t z s P pm pd hp jn vanish pure
  rw [E,show (12:K)=((11+1:ℕ):K) by norm_num,bx,sub_self] at d
  exact (div_ne_zero jp (mul_ne_zero (by norm_num) jn)) d.symm


/-- The current actual real D360 pure rule has degree exactly ten:
its normalized order-twelve read is strictly below one at the
explicit real root bracket. -/
theorem exists_real_d360_exact_quadrature :
    ∃ z : ℝ, z∈Set.Ioo ((4:ℝ)/9) (5/11) ∧ D360.realD.eval z=0 ∧
      ∃ t : Fin 7→ℝ, Function.Injective t ∧
        (∀ q : ℝ[X], q.natDegree≤10 → quad (seven_weights t) t q=integral01 q) ∧
        12*quad (seven_weights t) t ((1-X)^11)<1 := by
  obtain ⟨z,hz,root,t,inj,ez,eo,hr,_,_,_⟩ := real_pure_clock_entrance
  obtain ⟨P,pm,pd,zero,s,hp⟩ := real_pure_nodal hz.1 hz.2 t inj ez eo hr
  obtain ⟨_,_,p₄,_,np⟩ := interval_guards hz.1 hz.2
  have p₅ : (J5:ℝ[X]).eval z<0 := ((div_lt_iff₀ p₄).mp np).trans_eq (zero_mul _)
  have vanish : ∀ i, seven_weights t i=0 ∨ P.eval (t i)=0 := fun i => Or.inr (zero i)
  have pure : ∀ q : ℝ[X], q.natDegree≤10 → quad (seven_weights t) t q=integral01 q :=
    eleven_quadratures _ _ _ _ _ pm pd hp vanish (fun k hk => seven_weights_spec t inj ⟨k,hk⟩)
  refine ⟨z,hz,root,t,inj,pure,?_⟩
  apply sub_neg.mp
  rw [next_bush_defect _ _ _ _ _ pm pd hp p₄.ne' vanish pure]
  exact div_neg_of_neg_of_pos p₅ (mul_pos (by norm_num) p₄)

end RKResearch.Certified.Graded.DualMoment11.Jacobi

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.no_native_order_twelve
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.exists_real_d360_exact_quadrature
