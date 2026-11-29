module

public import RKCert.ReviewedNative.DIRK11ReverseWeightedProducer

@[expose] public section

/-! The compact K0 certificate forces the fourth ordinary diagonal
to be zero and determines its contribution to the first two V rows. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.WeightedChart

open Polynomial
open scoped Polynomial Matrix BigOperators

variable (C : WeightedChart)

theorem skeleton_polynomial (R : ℝ[X]) (Rcap : R.natDegree≤4) :
    ∃ F : ℝ[X], F.natDegree≤2 ∧
      ∀ i, mat C.skeleton (C.b*nodal C.x R) i=
        C.b i*(primitive R).eval (C.x i)+C.g i*F.eval (C.x i) := by
  classical
  have e (j : Fin 5) := C.skeleton_spec (j:ℕ) (by have := j.isLt; omega)
  choose G G0 Gd Ge using e
  let F := ∑ j : Fin 5, Polynomial.C (R.coeff (j:ℕ))*G j
  refine ⟨F,?_ ,?_⟩
  · unfold F
    exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_C_mul_le _ _).trans ((Gd j).trans (by have := j.isLt; omega)))
  have sum : R=∑ j : Fin 5, monomial (j:ℕ) (R.coeff (j:ℕ)) := by
    exact (R.as_sum_range' 5 (by omega)).trans
      (Fin.sum_univ_eq_sum_range (n:=5) (fun j => monomial j (R.coeff j))).symm
  have v : C.b*nodal C.x R=∑ j : Fin 5, (R.coeff (j:ℕ)) • (C.b*C.x^(j:ℕ)) := by
    ext i
    have d := congrArg (Polynomial.eval (C.x i)) sum
    simp only [eval_finsetSum,eval_monomial] at d
    simp only [Pi.mul_apply,nodal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
    rw [d,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have p (i : Stage) : (primitive R).eval (C.x i)=
      ∑ j : Fin 5, (R.coeff (j:ℕ))*(((j.val+1:ℕ):ℝ)⁻¹)*(C.x i)^((j:ℕ)+1) := by
    have d := congrArg (fun U : ℝ[X] => (primitive U).eval (C.x i)) sum
    simp only [map_sum,eval_finsetSum,primitive_monomial,eval_monomial] at d
    rw [d]
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro i
  rw [v,map_sum,p]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Ge,moment,F,
    eval_finsetSum,eval_mul,eval_C,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- On the first seven non-origin rows an action on the specified
ordinary quartic comes only from the one column at X=1. -/
theorem skeleton_single_column (R : ℝ[X])
    (R0 : R.eval (C.x 0)=0) (Rold : ∀ j : Fin 3, R.eval (C.x (ord 3 (by decide) j))=0)
    (i : Stage) (hi : i.val<8) :
    mat C.skeleton (C.b*nodal C.x R) i=
      C.skeleton i 4*(C.b 4*R.eval (C.x 4)) := by
  rw [mat_dot]
  unfold dot
  rw [Finset.sum_eq_single (4:Stage)]
  · rfl
  · intro j _ nj
    change C.skeleton i j*(C.b j*R.eval (C.x j))=0
    by_cases h0 : j=0
    · subst j; rw [R0,mul_zero,mul_zero]
    by_cases j4 : 4<j.val
    · by_cases e : j=8
      · subst j; rw [C.skeleton_at_a,C.tapEarly i hi,zero_mul]
      · rw [C.skeleton_off i j h0 j4 e,zero_mul]
    have nv0 : j.val≠0 := fun e => h0 (Fin.ext e)
    have nv4 : j.val≠4 := fun e => nj (Fin.ext e)
    let k : Fin 3 := ⟨j.val-1,by omega⟩
    have ej : ord 3 (by decide) k=j := Fin.ext (by simp only [ord_val]; dsimp [k]; omega)
    have z := Rold k
    rw [ej] at z
    rw [z,mul_zero,mul_zero]
  · simp

/-- Exact ordinary zero diagonal and the two old normalized fourth
column contributions. No finite-field or numerical rank test enters. -/
theorem fourth_actual (R K : ℝ[X]) (Rcap : R.natDegree≤4) (Kcap : K.natDegree≤2)
    (R0 : R.eval (C.x 0)=0) (Rold : ∀ j : Fin 3, R.eval (C.x (ord 3 (by decide) j))=0)
    (R4 : R.eval (C.x 4)≠0)
    (pay : ∀ j : Fin 4, C.b (ord 4 (by decide) j)*(primitive R).eval (C.x (ord 4 (by decide) j))+
      C.g (ord 4 (by decide) j)*K.eval (C.x (ord 4 (by decide) j))=0) :
    C.skeleton 4 4=0 ∧
      ∀ i : Stage, i.val<8 → C.b i=0 →
        C.skeleton i 4*(C.b 4*R.eval (C.x 4))=C.g i*K.eval (C.x i) := by
  obtain ⟨F,Fcap,hF⟩ := C.skeleton_polynomial R Rcap
  have inj : Function.Injective (C.x∘ord 3 (by decide)) := by
    intro i j e
    let i' : Fin 4 := ⟨i.val,i.isLt.trans (by decide : 3<4)⟩
    let j' : Fin 4 := ⟨j.val,j.isLt.trans (by decide : 3<4)⟩
    have f : (C.x∘ord 4 (by decide)) i'=(C.x∘ord 4 (by decide)) j' := e
    exact Fin.ext (congrArg (fun v : Fin 4 => v.val) (C.ordinaryGap f))
  have f_eq : F=K := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ inj.injOn
    · simp only [Finset.card_univ,Fintype.card_fin]
      exact (degree_le_of_natDegree_le Fcap).trans_lt (by decide : ((2:ℕ):WithBot ℕ)<3)
    · simp only [Finset.card_univ,Fintype.card_fin]
      exact (degree_le_of_natDegree_le Kcap).trans_lt (by decide : ((2:ℕ):WithBot ℕ)<3)
    · intro j _
      let i := ord 3 (by decide) j
      have h4 : i.val<4 := by dsimp only [i,ord_val]; have := j.isLt; omega
      have hz : C.skeleton i 4=0 := C.skeleton_lower h4
      have h := C.skeleton_single_column R R0 Rold i (h4.trans (by decide))
      rw [hz,zero_mul,hF] at h
      let k : Fin 4 := ⟨j.val,j.isLt.trans (by decide : 3<4)⟩
      have hh : C.b i*(primitive R).eval (C.x i)+C.g i*K.eval (C.x i)=0 := pay k
      apply (mul_left_cancel₀ (C.earlyG j) : _)
      change C.g i*F.eval (C.x i)=C.g i*K.eval (C.x i)
      linarith only [h,hh]
  rw [f_eq] at hF
  have b4 : C.b 4≠0 := C.ordinaryB 3
  constructor
  · have h := C.skeleton_single_column R R0 Rold 4 (by decide)
    have p4 : C.b 4*(primitive R).eval (C.x 4)+C.g 4*K.eval (C.x 4)=0 := pay (3:Fin 4)
    rw [hF,p4] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (mul_ne_zero b4 R4)
  · intro i h b
    rw [←C.skeleton_single_column R R0 Rold i h,hF,b,zero_mul,zero_add]

end RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.WeightedChart

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.WeightedChart.fourth_actual
