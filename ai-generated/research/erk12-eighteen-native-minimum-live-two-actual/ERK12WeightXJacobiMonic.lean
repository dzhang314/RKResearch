module
public import ERK12WeightXCubicScalarData
public import RKCert.ReviewedNative.NativePrimitiveMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic

open Polynomial
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def j5Coeffs (K : Type*) [Field K] : Fin 6→ K :=
  ![-6,105,-560,1260,-1260,462]
def j6Coeffs (K : Type*) [Field K] : Fin 7→ K :=
  ![7,-168,1260,-4200,6930,-5544,1716]

def weightXJ5 (K : Type*) [Field K] : K[X] := ofFn 6 (j5Coeffs K)
def weightXJ6 (K : Type*) [Field K] : K[X] := ofFn 7 (j6Coeffs K)

private theorem degree_j5_le : (weightXJ5 K).natDegree≤ 5 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)
private theorem degree_j6_le : (weightXJ6 K).natDegree≤ 6 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)
private theorem coeff_j5 : (weightXJ5 K).coeff 5=462 := by
  rw [weightXJ5,ofFn_coeff_eq_val_of_lt _ (by decide : (5:ℕ) < 6)]
  norm_num [j5Coeffs]
private theorem coeff_j6 : (weightXJ6 K).coeff 6=1716 := by
  rw [weightXJ6,ofFn_coeff_eq_val_of_lt _ (by decide : (6:ℕ) < 7)]
  norm_num [j6Coeffs]

theorem eval_weightXJ5 (x : K) : (weightXJ5 K).eval x=j5 x := by
  rw [weightXJ5,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [j5Coeffs,j5] <;> ring

theorem eval_weightXJ6 (x : K) : (weightXJ6 K).eval x=j6 x := by
  rw [weightXJ6,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [j6Coeffs,j6] <;> ring

def wxMoment {E : Type*} [Field E] (k : ℕ) : (E[X]) →ₗ[E] E :=
  (leval 1).comp (primitive.comp (LinearMap.mulLeft E (X^(k+1):E[X])))

private theorem wx_moment_ofFn {n : ℕ} (a : Fin n→ K) (k : ℕ) :
    wxMoment k (ofFn n a)=∑ j : Fin n,a j/((k+j.val+2:ℕ):K) := by
  change (primitive (X^(k+1)*ofFn n a)).eval 1=_
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
  congr 2
  omega

theorem wx_moment_j5 (i : Fin 5) : wxMoment i.val (weightXJ5 K)=0 := by
  rw [weightXJ5,wx_moment_ofFn]
  fin_cases i <;> norm_num [j5Coeffs,Fin.sum_univ_succ]

theorem wx_moment_j6 (i : Fin 6) : wxMoment i.val (weightXJ6 K)=0 := by
  rw [weightXJ6,wx_moment_ofFn]
  fin_cases i <;> norm_num [j6Coeffs,Fin.sum_univ_succ]

private theorem degree_below_of_cancel {P Q : K[X]} {n : ℕ}
    (p : P.natDegree≤ n+1) (q : Q.natDegree≤ n+1) (c : P.coeff (n+1)=Q.coeff (n+1)) :
    (P-Q).natDegree≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases h : i=n+1
  · rw [h,coeff_sub,c,sub_self]
  · have above : n+1< i := by omega
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (p.trans_lt above),
      coeff_eq_zero_of_natDegree_lt (q.trans_lt above),sub_zero]

/-- Five paid weight-X moments put the monic degree-six hull exactly
in the two adjacent normalized Jacobi directions. Cauchy separation of
the residual degree-four polynomial is sufficient, so no ordering or
sign assumption is used in this scalar normalization. -/
theorem weight_x_monic_six_pencil {Q : K[X]} (mon : Q.Monic) (degree : Q.natDegree=6)
    (paid : ∀ k≤ 4,(primitive (X^(k+1)*Q)).eval 1=0) :
    ∃ τ : K,∀ x : K,Q.eval x=(1716:K)⁻¹*j6 x+τ*j5 x := by
  let a : K := (1716:K)⁻¹
  let R := Q-C a*weightXJ6 K
  have c : Q.coeff 6=1 := by rw [←degree,coeff_natDegree]; exact mon
  have cMatch : Q.coeff 6=(C a*weightXJ6 K).coeff 6 := by
    rw [c,coeff_C_mul,coeff_j6]
    norm_num [a]
  have dR : R.natDegree≤ 5 :=
    degree_below_of_cancel (n:=5) (le_of_eq degree) ((natDegree_C_mul_le _ _).trans degree_j6_le) cMatch
  let τ := R.coeff 5/462
  let P := R-C τ*weightXJ5 K
  have rMatch : R.coeff 5=(C τ*weightXJ5 K).coeff 5 := by
    rw [coeff_C_mul,coeff_j5,show τ=R.coeff 5/462 from rfl,div_mul_cancel₀ _ (by norm_num)]
  have dP : P.natDegree≤ 4 :=
    degree_below_of_cancel (n:=4) dR ((natDegree_C_mul_le _ _).trans degree_j5_le) rMatch
  have zeros (i : Fin 5) : wxMoment i.val P=0 := by
    have q : wxMoment i.val Q=0 := paid i.val (by have := i.isLt;omega)
    have f := wx_moment_j5 (K:=K) i
    have g : wxMoment i.val (weightXJ6 K)=0 := wx_moment_j6 (K:=K) (Fin.castLE (by decide) i)
    change wxMoment i.val (Q-C a*weightXJ6 K-C τ*weightXJ5 K)=0
    rw [←smul_eq_C_mul,←smul_eq_C_mul]
    simp only [map_sub,map_smul,q,f,g,smul_zero,sub_zero]
  have gone : P=0 := by
    apply NativeMoments.x_moments_detect dP
    intro i
    rw [←mul_assoc,←pow_succ]
    exact zeros i
  have equal : Q=C a*weightXJ6 K+C τ*weightXJ5 K := by
    have e := sub_eq_zero.mp gone
    change Q-C a*weightXJ6 K=C τ*weightXJ5 K at e
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  refine ⟨τ,fun x=>?_⟩
  rw [equal,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_weightXJ6,eval_weightXJ5]

#print axioms weight_x_monic_six_pencil

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
