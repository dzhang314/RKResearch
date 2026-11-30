module

public import LeakPolynomialReal
public import NativeEndpointSquare

@[expose] public section

namespace ERKPhysical.Leak
open Cards NativeScalar FinalQuadratic Polynomial Finset
open scoped Matrix
set_option maxRecDepth 130000
set_option maxHeartbeats 0

theorem polCoeff (cs : List ℝ) (j : Nat) : (pol cs).coeff j=(cs[j]?).getD 0 := by
  induction cs generalizing j with
  | nil => simp [pol]
  | cons v vs ih =>
    cases j with
    | zero => simp [pol]
    | succ j => simpa [pol,coeff_add,coeff_C_succ,coeff_X_mul] using ih j

private theorem sum10_open (f : Nat→ℝ) : (∑ i∈range 10,f i)=0+f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  rw [sum_range_succ f 9,
    sum_range_succ f 8,
    sum_range_succ f 7,
    sum_range_succ f 6,
    sum_range_succ f 5,
    sum_range_succ f 4,
    sum_range_succ f 3,
    sum_range_succ f 2,
    sum_range_succ f 1,
    sum_range_succ f 0,sum_range_zero]


private theorem jacobi5_beta (j : Nat) (hj : j<4) : mu 10 (X^j*P₅)=0 := by
  have h : j=0∨j=1∨j=2∨j=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    rw [mu_apply,sum10_open] <;>
    norm_num [coeff_X_pow_mul',P₅,P5const,coeffs,polCoeff,simpleMoment,arReal]

private theorem jacobi6_beta (j : Nat) (hj : j<4) : mu 10 (X^j*P₆)=0 := by
  have h : j=0∨j=1∨j=2∨j=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;>
    rw [mu_apply,sum10_open] <;>
    norm_num [coeff_X_pow_mul',P₆,P6const,coeffs,polCoeff,simpleMoment,arReal]

theorem leakageBeta (j : Nat) (hj : j<4) :
    mu 10 (X^j*((X-C (v 3))*Gpoly))=0 := by
  rw [actualJacobiProduct]
  let u:=v 3
  let s:=v leakScale
  have he : X^j*(C s*(C (P₆.eval u)*P₅-C (P₅.eval u)*P₆))=
       (s*P₆.eval u) • (X^j*P₅) - (s*P₅.eval u) • (X^j*P₆) := by
    simp only [Polynomial.smul_eq_C_mul,map_mul]
    ring
  change mu 10 (X^j*(C s*(C (P₆.eval u)*P₅-C (P₅.eval u)*P₆)))=0
  rw [he,map_sub,map_smul,map_smul,jacobi5_beta j hj,jacobi6_beta j hj]
  simp

private theorem pol_degree (cs : List ℝ) : (pol cs).natDegree≤cs.length-1 := by
  induction cs with
  | nil=>simp [pol]
  | cons a cs ih =>
    cases cs with
    | nil=>simp [pol]
    | cons v vs =>
      have hn := natDegree_add_le (C a) (X*pol (v::vs))
      have hy := natDegree_mul_le (p:=(X:ℝ[X])) (q:=pol (v::vs))
      simp only [natDegree_C,natDegree_X,List.length_cons] at hn hy ih
      rw [pol]
      simp only [List.length_cons]
      omega

theorem degree_G : Gpoly.natDegree≤5 := by
  have h:=pol_degree (gIds.map v)
  have e : (gIds.map v).length=6 := by simp [gIds]
  rw [e] at h
  exact h

theorem degree_Beta_le (j : Nat) :
    (X^j*((X-C (v 3))*Gpoly)).natDegree≤j+6 := by
  have h := natDegree_mul_le (p:=(X-C (v 3):ℝ[X])) (q:=Gpoly)
  rw [natDegree_X_sub_C] at h
  have out := natDegree_mul_le (p:=(X:ℝ[X])^j) (q:=(X-C (v 3))*Gpoly)
  rw [natDegree_X_pow] at out
  have d := degree_G
  omega

theorem physicalLeakageMoment (k : Nat) (hk : k<4) :
    ∑ i : Fin 17,p i*(clock i)^k*((clock i-v 3)*Gpoly.eval (clock i))=0 := by
  let P := X^k*((X-C (v 3))*Gpoly)
  have nd := degree_Beta_le k
  have hd : P.degree<10 := by
    refine degree_le_natDegree.trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (by change (X^k*((X-C (v 3))*Gpoly)).natDegree<10; omega)
  have h := actualPolynomialShift P hd
  have hz : mu 10 P=0 := leakageBeta k hk
  rw [hz] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [P,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  ring

#print axioms leakageBeta
#print axioms physicalLeakageMoment
end ERKPhysical.Leak
