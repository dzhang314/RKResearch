module
public import ERK12NativeFiveGridLiftStep
public import ERKNativeAnchoredFixedProfilePole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

/-- The first clock alias on the four opened labels has exactly
the top cubic coefficient, even when that coefficient vanishes. -/
theorem quartic_opens_shifted_lift_degree (T U : K[X]) (a : K)
    (Tm : T.Monic) (Td : T.natDegree=4) (Ud : U.natDegree ≤ 3) :
    ((X-C a)*U-C (U.coeff 3)*T).natDegree ≤ 3 := by
  let F := (X-C a)*U-C (U.coeff 3)*T
  have xd : (X-C a).natDegree ≤ 1 := (natDegree_X_sub_C _).le
  have hp : ((X-C a)*U).natDegree ≤ 4 := natDegree_mul_le_of_le xd Ud
  have hc : (C (U.coeff 3)*T).natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans Td.le
  have topT : T.coeff 4=1 := by rw [←Td,coeff_natDegree,Tm.leadingCoeff]
  have x1 : (X-C a).coeff 1=1 := by simp
  have hf : F.natDegree ≤ 4 := (natDegree_sub_le _ _).trans (max_le hp hc)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases eq : n=4
  · subst n
    change (((X-C a)*U-C (U.coeff 3)*T).coeff (1+3))=0
    rw [coeff_sub,padded_top_product_coeff (X-C a) U xd Ud,x1,one_mul]
    change U.coeff 3-(C (U.coeff 3)*T).coeff 4=0
    rw [coeff_C_mul,topT,mul_one,sub_self]
  · exact coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree<n)

/-- When a true read is divided by the fixed quartic, the
possible extra quadratic correction cancels exactly at its
top coefficient. This is literal polynomial arithmetic, not
a claim about the forward tableau's rank. -/
theorem quartic_jacobi_read_residual_degree
    {R U P T S : K[X]} (a : K)
    (Tm : T.Monic) (Td : T.natDegree=4)
    (Rd : R.natDegree ≤ 2) (Ud : U.natDegree ≤ 3) (Pd : P.natDegree ≤ 1)
    (rep : R*U=P*T.derivative+T*S) :
    S.natDegree ≤ 1 ∧ ((X-C a)*S-C (U.coeff 3)*R).natDegree ≤ 1 := by
  have Dp : T.derivative.natDegree ≤ 3 := (natDegree_derivative_le T).trans (by rw [Td])
  have Pread : (P*T.derivative).natDegree ≤ 4 := natDegree_mul_le_of_le Pd Dp
  have mulcap : (R*U).natDegree ≤ 5 := natDegree_mul_le_of_le Rd Ud
  have sdeg : S.natDegree ≤ 1 := by
    by_cases zz : S=0
    · simp [zz]
    have eq : T*S=R*U-P*T.derivative := by
      rw [rep,add_sub_cancel_left]
    have size : (T*S).natDegree ≤ 5 := by
      rw [eq]
      exact (natDegree_sub_le _ _).trans (max_le mulcap (Pread.trans (by decide)))
    rw [natDegree_mul Tm.ne_zero zz,Td] at size
    omega
  refine ⟨sdeg,?_⟩
  have topT : T.coeff 4=1 := by rw [←Td,coeff_natDegree,Tm.leadingCoeff]
  have eq := congrArg (fun F : K[X]=>F.coeff 5) rep
  change (R*U).coeff 5=(P*T.derivative+T*S).coeff 5 at eq
  have RU : (R*U).coeff 5=R.coeff 2*U.coeff 3 := padded_top_product_coeff R U Rd Ud
  have TS : (T*S).coeff 5=S.coeff 1 := by
    change (T*S).coeff (4+1)=S.coeff 1
    rw [padded_top_product_coeff T S Td.le sdeg,topT,one_mul]
  rw [RU,coeff_add,coeff_eq_zero_of_natDegree_lt (Pread.trans_lt (by decide)),zero_add,TS] at eq
  have xd : (X-C a).natDegree ≤ 1 := (natDegree_X_sub_C _).le
  have x1 : (X-C a).coeff 1=1 := by simp
  have h1 : ((X-C a)*S).natDegree ≤ 2 := natDegree_mul_le_of_le xd sdeg
  have h2 : (C (U.coeff 3)*R).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans Rd
  have bound : ((X-C a)*S-C (U.coeff 3)*R).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le h1 h2)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases eqn : n=2
  · subst n
    change (((X-C a)*S-C (U.coeff 3)*R).coeff (1+1))=0
    rw [coeff_sub,padded_top_product_coeff (X-C a) S xd sdeg,x1,one_mul]
    change S.coeff 1-(C (U.coeff 3)*R).coeff 2=0
    rw [coeff_C_mul,←eq,mul_comm,sub_self]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

variable [CharZero K]

/-- Four tied records determine the cubic part of the doubly
anchored lift; the literal free slot is zero for this test
direction. Its shifted inverse pays exactly one quartic alias. -/
theorem one_free_linear_anchored_shift_lift
    (M : Finset K) (five : M.card=5) {γ a : K} (γM : γ ∈ M)
    (x0 : ∀ x ∈ M,x ≠ 0)
    (T : K[X]) (Tm : T.Monic) (Td : T.natDegree=4)
    (roots : ∀ x ∈ M,x ≠ γ → T.eval x=0)
    (z : K→K) (zγ : z γ=0) (P : K[X]) {f : K[X]}
    (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0)
    (paid : ∀ x ∈ M,(primitive f).eval x=(x-a)*z x*P.eval x) :
    ∃ U : K[X], U.natDegree ≤ 3 ∧
      (∀ x ∈ M,x ≠ γ → x^2*(x-γ)*U.eval x=z x*P.eval x) ∧
      f=(((X:K[X])^2*(X-C γ))*((X-C a)*U-C (U.coeff 3)*T)).derivative := by
  let S := M.erase γ
  let aux (x : K) := z x*P.eval x/(x^2*(x-γ))
  let U := Lagrange.interpolate S id aux
  have four : S.card=4 := by dsimp only [S]; rw [Finset.card_erase_of_mem γM,five]
  have Ud : U.natDegree ≤ 3 := by
    by_cases uz : U=0
    · simp [uz]
    have dd := Lagrange.degree_interpolate_lt (s:=S) (v:=id) aux (Set.injOn_id (S:Set K))
    change U.degree < (S.card:WithBot ℕ) at dd
    have e := (natDegree_lt_iff_degree_lt uz).mpr dd
    omega
  have trace (x : K) (xm : x ∈ M) (xγ : x ≠ γ) :
      x^2*(x-γ)*U.eval x=z x*P.eval x := by
    have v := Lagrange.eval_interpolate_at_node (s:=S) (v:=id) aux
      (Set.injOn_id (S:Set K)) (show x ∈ S from Finset.mem_erase.mpr ⟨xγ,xm⟩)
    change U.eval x=z x*P.eval x/(x^2*(x-γ)) at v
    rw [v,mul_comm,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (x0 x xm)) (sub_ne_zero.mpr xγ))]
  let W := (X-C a)*U-C (U.coeff 3)*T
  let L := (X-C γ)*W
  have Wd : W.natDegree ≤ 3 := quartic_opens_shifted_lift_degree T U a Tm Td Ud
  have Ld : L.natDegree ≤ 4 := natDegree_mul_le_of_le (natDegree_X_sub_C _).le Wd
  have fit (x : K) (xm : x ∈ M) : (primitive f).eval x=x^2*L.eval x := by
    rw [paid x xm]
    by_cases same : x=γ
    · subst x
      simp only [L,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,mul_zero,zγ]
    · simp only [L,W,eval_sub,eval_mul,eval_X,eval_C,roots x xm same,mul_zero,sub_zero]
      linear_combination -(x-a)*trace x xm same
  have fpoly := paid_anchored_primitive_inverse_is_derivative M five x0 fd f0 Ld fit
  refine ⟨U,Ud,trace,?_⟩
  rw [fpoly]
  change (((X:K[X])^2*((X-C γ)*W)).derivative)=(((X:K[X])^2*(X-C γ))*W).derivative
  rw [mul_assoc]

#print axioms quartic_jacobi_read_residual_degree
#print axioms one_free_linear_anchored_shift_lift
end
end RKResearch.Certified.Graded.ERK12
end
