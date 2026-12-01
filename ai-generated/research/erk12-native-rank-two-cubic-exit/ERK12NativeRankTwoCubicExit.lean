module
public import ERK12NativeRankTwoProfileReads
public import ERK12NativeCoprimeAnchoredNumerator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def fixedRankTwoTailInput (K : Type*) [Field K] : K[X] :=
  fixedRankTwoQuintic (175/2904) (-925/1452) (700/363) (-525/242) (35/44)

def fixedRankTwoTailHead (K : Type*) [Field K] : K[X] :=
  (X-1)*(C 12*X-C 7)

omit [CharZero K] in
theorem fixed_rank_two_tail_head_eval (x : K) :
    (fixedRankTwoTailHead K).eval x=(x-1)*(12*x-7) := by
  simp only [fixedRankTwoTailHead,eval_sub,eval_mul,eval_X,eval_one,eval_C]

omit [CharZero K] in
theorem fixed_rank_two_tail_head_degree : (fixedRankTwoTailHead K).natDegree ≤ 2 := by
  have L : (X-(1:K[X])).natDegree≤1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h : (C (12:K)*X).natDegree≤1 := (natDegree_C_mul_le _ _).trans (by simp)
  have R : (C (12:K)*X-C 7).natDegree≤1 :=
    (natDegree_sub_le _ _).trans (max_le h (by simp))
  exact natDegree_mul_le_of_le L R

/-- Literal cubic primitive ratio of the anchored input surviving
the first two full-grid residual marks at 1 and 7/12. -/
theorem fixed_rank_two_tail_reads {x : K} (root : originalLobattoClockD x=0) :
    (fixedRankTwoTailInput K).eval x=fixedRankTwoWeight x*(fixedRankTwoTailHead K).eval x ∧
    (primitive (fixedRankTwoTailInput K)).eval x=fixedRankTwoWeight x*
      ((175/528)*(x-1)-3*(x-1)*(x-7/12)^2) := by
  unfold originalLobattoClockD at root
  constructor
  · simp only [fixedRankTwoTailInput,fixed_rank_two_quintic_eval,
      fixed_rank_two_tail_head_eval,fixed_rank_two_weight_eval]
    linear_combination (-5*x*(264*x^2-286*x+35)/2904)*root
  · simp only [fixedRankTwoTailInput,fixed_rank_two_quintic_primitive_eval,fixed_rank_two_weight_eval]
    linear_combination (5*x^2*(396*x^2-660*x+259)/17424)*root

/-- This is the primitive of the integer-scaled actual terminal model.
The slope is 22/7 when the weight uses the monic D derivative. -/
theorem fixed_rank_two_terminal_primitive_ratio {x : K}
    (root : originalLobattoClockD x=0) :
    (primitive ((X:K[X])*originalLobattoPolynomial)).eval x=
      fixedRankTwoWeight x*((22/7)*(x-1)) := by
  have p : ((X:K[X])*originalLobattoPolynomial)=
      fixedRankTwoQuintic (-1) 20 (-120) 300 (-330)+monomial 6 132 := by
    letI : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_X,original_lobatto_poly_eval,eval_add,fixed_rank_two_quintic_eval,eval_monomial]
    unfold originalLobattoClockD
    ring
  rw [p,map_add,eval_add,fixed_rank_two_quintic_primitive_eval,primitive_monomial,eval_monomial,
    fixed_rank_two_weight_eval]
  unfold originalLobattoClockD at root
  norm_num
  linear_combination (x^2/42)*root

/-- The terminal alias leaves only one affine multiple of X−1.
It is fixed by the existing 7/12 mark. A third distinct mark
or genuine completion cannot be a root of the resulting cubic. -/
theorem fixed_rank_two_paid_cubic_false
    (M : Finset K) (five : M.card=5) {P : K[X]} (degree : P.natDegree≤3)
    (k s : K) (s1 : s≠1) (s2 : s≠7/12)
    (reads : ∀ x∈M,P.eval x=k*(x-1)-3*(x-1)*(x-7/12)^2)
    (second : P.eval (7/12)=0) (third : P.eval s=0) : False := by
  let L := X-C (1:K)
  let T := X-C (7/12:K)
  let Q := C k*L-C 3*(L*T^2)
  have ld : L.natDegree≤1 := (natDegree_X_sub_C _).le
  have td : T.natDegree≤1 := (natDegree_X_sub_C _).le
  have td2 : (T^2).natDegree≤2 := (natDegree_pow_le (p:=T) (n:=2)).trans (by omega)
  have qd : Q.natDegree≤3 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (ld.trans (by decide)))
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le ld td2)))
  have qe (x : K) : Q.eval x=k*(x-1)-3*(x-1)*(x-7/12)^2 := by
    simp only [Q,L,T,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
    ring
  have e : P=Q := equal_poly_of_natDegree_lt_finite_grid M (by omega) (by omega)
    (fun x xm=>(reads x xm).trans (qe x).symm)
  rw [e,qe] at second third
  have z : k=0 := by
    rw [sub_self,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at second
    exact (mul_eq_zero.mp second).resolve_right (by norm_num)
  rw [z,zero_mul,zero_sub,neg_eq_zero] at third
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr s1))
    (pow_ne_zero 2 (sub_ne_zero.mpr s2))) third

#print axioms fixed_rank_two_tail_reads
#print axioms fixed_rank_two_terminal_primitive_ratio
#print axioms fixed_rank_two_paid_cubic_false
end
end RKResearch.Certified.Graded.ERK12
end
