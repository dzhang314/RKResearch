module
public import ERK12NativeCardinalPairBezout
public import RKCert.ReviewedNative.NativePrimitiveMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def fixedFiveCoefficients (K : Type*) [Field K] : Fin 6→ K := ![-1,20,-120,300,-330,132]

def fixedLobattoFive (K : Type*) [Field K] : K[X] := ofFn 6 (fixedFiveCoefficients K)

theorem fixed_lobatto_five_natDegree_le : (fixedLobattoFive K).natDegree≤ 5 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem fixed_lobatto_five_eval (x : K) : (fixedLobattoFive K).eval x=originalLobattoClockD x := by
  rw [fixedLobattoFive,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [fixedFiveCoefficients,originalLobattoClockD] <;> ring

theorem fixed_lobatto_five_reflect (x : K) :
    originalLobattoClockD (1-x)=-originalLobattoClockD x := by
  simp only [originalLobattoClockD]
  ring

private theorem fixed_lobatto_five_coeff5 : (fixedLobattoFive K).coeff 5=132 := by
  rw [fixedLobattoFive,ofFn_coeff_eq_val_of_lt _ (by decide : (5:ℕ)< 6)]
  norm_num [fixedFiveCoefficients]

private theorem prim_weight_x_ofFn (a : Fin 6→ K) (k : ℕ) :
    (primitive (X^(k+1)*ofFn 6 a)).eval 1=∑ j : Fin 6,a j/((k+j.val+2:ℕ):K) := by
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
  congr 2
  omega

theorem fixed_lobatto_five_weight_x_moment :
    (primitive (X*fixedLobattoFive K)).eval 1=(1/42:K) := by
  change (primitive (X*ofFn 6 (fixedFiveCoefficients K))).eval 1=_
  rw [←pow_one (X:K[X]),prim_weight_x_ofFn]
  norm_num [fixedFiveCoefficients,Fin.sum_univ_succ]

private theorem fixed_lobatto_five_weight_both_moments (i : Fin 5) :
    (primitive (X^i.val*((1-X)*(X*fixedLobattoFive K)))).eval 1=0 := by
  have split : X^i.val*((1-X)*(X*fixedLobattoFive K))=
      X^(i.val+1)*fixedLobattoFive K-X^((i.val+1)+1)*fixedLobattoFive K := by
    rw [pow_succ _ (i.val+1),pow_succ _ i.val]
    ring
  rw [split,map_sub,eval_sub,fixedLobattoFive,prim_weight_x_ofFn,prim_weight_x_ofFn]
  fin_cases i <;> norm_num [fixedFiveCoefficients,Fin.sum_univ_succ]

/-- The fixed monic degree-five X(1−X) orthogonal hull, recognized
from its five exact primitive moments with no sign assumptions. -/
theorem fixed_lobatto_five_of_paid_moments {Q : K[X]} (monic : Q.Monic) (degree : Q.natDegree=5)
    (paid : ∀ k≤ 4,(primitive (X^k*((1-X)*(X*Q)))).eval 1=0) :
    Q=C ((132:K)⁻¹)*fixedLobattoFive K := by
  let a : K := (132:K)⁻¹
  let F := fixedLobattoFive K
  let W := Q-C a*F
  let P : K[X] := X*W
  have coeffQ : Q.coeff 5=1 := by rw [←degree,coeff_natDegree]; exact monic
  have cF : (C a*F).coeff 5=1 := by
    rw [coeff_C_mul,show F.coeff 5=132 from fixed_lobatto_five_coeff5]
    norm_num [a]
  have dF : (C a*F).natDegree≤ 5 :=
    (natDegree_C_mul_le _ _).trans fixed_lobatto_five_natDegree_le
  have dW : W.natDegree≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change (Q-C a*F).coeff i=0
    by_cases h : i=5
    · rw [h,coeff_sub,coeffQ,cF,sub_self]
    · have greater : 5< i := by omega
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (degree.trans_lt greater),
        coeff_eq_zero_of_natDegree_lt (dF.trans_lt greater),sub_zero]
  have dP : P.natDegree≤ 5 := natDegree_mul_le_of_le (by simp : (X:K[X]).natDegree≤ 1) dW
  have po : P.eval 0=0 := by simp [P]
  have gone : P=0 := by
    apply NativeMoments.endpoint_moments_detect dP po
    intro i
    have split : X^i.val*((1-X)*P)=X^i.val*((1-X)*(X*Q))-
        a•(X^i.val*((1-X)*(X*F))) := by
      simp only [P,W,smul_eq_C_mul]
      ring
    have aTest : (primitive (X^i.val*((1-X)*(X*Q)))).eval 1=0 := paid i.val (by have :=i.isLt;omega)
    have bTest : (primitive (X^i.val*((1-X)*(X*F)))).eval 1=0 := fixed_lobatto_five_weight_both_moments i
    rw [split,map_sub,map_smul,eval_sub,eval_smul,aTest,bTest,smul_zero,sub_zero]
  have wZero : W=0 := (mul_eq_zero.mp gone).resolve_left X_ne_zero
  exact sub_eq_zero.mp wZero

#print axioms fixed_lobatto_five_of_paid_moments

end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
