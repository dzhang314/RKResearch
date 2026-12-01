module
public import ERK12NativeCommonClockDeflation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Deflate only the genuine common model polynomial. The scalar
anchor is always f = X F, so Q(0) does not change the algebraic map. -/
def commonNormalizedNumerator (M J : Finset K) (q F p : K[X]) : K[X] :=
  q*F+originalDeflatedD M J*p

theorem common_normalized_numerator_cleared
    (M J : Finset K) (T D Q q F p : K[X])
    (ds : D=T*originalDeflatedD M J) (qs : Q=T*q) (x : K) :
    Q.eval x*((X:K[X])*F).eval x+(x*D.eval x)*p.eval x=
      T.eval x*x*(commonNormalizedNumerator M J q F p).eval x := by
  simp only [ds,qs,commonNormalizedNumerator,eval_mul,eval_X,eval_add]
  ring

/-- At fixed normalized numerator, the scalar values at all actual
common roots may be set independently. Interpolation divides only by
x at these nonzero roots and by q at the noncommon fixed roots.
No derivative, normalization of a pole, or common q-value is assumed. -/
theorem common_normalized_numerator_surjective
    (M J : Finset K) (five : M.card=5) (sub : J⊆M)
    (nonzero : ∀ x∈J,x≠0) (q : K[X]) (guard : ∀ x∈M \ J,q.eval x≠0)
    {r : ℕ} (r1 : 1≤r) (qd : q.natDegree+J.card≤r)
    (num : K[X]) (bound : num.natDegree+J.card≤r+4) (v : K→K) :
    ∃ F p : K[X],F.natDegree≤4 ∧ p.natDegree+1≤r ∧
      num=commonNormalizedNumerator M J q F p ∧
      ∀ x∈J,((X:K[X])*F).eval x=v x := by
  let value (x : K) := if x∈J then v x/x else num.eval x/q.eval x
  let F := Lagrange.interpolate M id value
  have reads (x : K) (xm : x∈M) : F.eval x=value x :=
    Lagrange.eval_interpolate_at_node (s:=M) (v:=id) value (Set.injOn_id (M:Set K)) xm
  have fd : F.natDegree≤4 := by
    by_cases z : F=0
    · simp [z]
    have d := Lagrange.degree_interpolate_lt (s:=M) (v:=id) value (Set.injOn_id (M:Set K))
    change F.degree<(M.card:WithBot ℕ) at d
    have e := (natDegree_lt_iff_degree_lt z).mpr d
    omega
  have old (x : K) (xm : x∈M \ J) : (num-q*F).eval x=0 := by
    have both := Finset.mem_sdiff.mp xm
    rw [eval_sub,eval_mul,reads x both.1]
    change num.eval x-q.eval x*(if x∈J then v x/x else num.eval x/q.eval x)=0
    rw [ite_eq_right both.2,mul_comm,div_mul_cancel₀ _ (guard x xm),sub_self]
  let H := finiteClockFactors (M \ J)
  obtain ⟨u,_,rep⟩ := finite_clock_factors_divide_paid_polynomial (M \ J) (num-q*F)
    (s:=(num-q*F).natDegree) (by omega) old
  change num-q*F=H*u at rep
  have Hd : H.natDegree+J.card=5 := by
    rw [show H.natDegree=(M \ J).card from finite_clock_factors_degree _,
      Finset.card_sdiff_of_subset sub]
    exact (Nat.sub_add_cancel (Finset.card_le_card sub)).trans five
  have ud : u.natDegree+1≤r := by
    by_cases z : u=0
    · simpa only [z,natDegree_zero,zero_add] using r1
    have product : (q*F).natDegree+J.card≤r+4 := by
      have d : (q*F).natDegree≤q.natDegree+F.natDegree := natDegree_mul_le
      omega
    have md : max num.natDegree (q*F).natDegree+J.card≤r+4 := by omega
    have up : (num-q*F).natDegree+J.card≤r+4 :=
      (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans md
    rw [rep,natDegree_mul (finite_clock_factors_monic (M \ J)).ne_zero z] at up
    change H.natDegree+u.natDegree+J.card≤r+4 at up
    omega
  let p := C (132:K)⁻¹*u
  have pd : p.natDegree+1≤r := (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans ud
  have pRep : originalDeflatedD M J*p=H*u := by
    calc
      _ = (C (132:K)*C (132:K)⁻¹)*(H*u) := by
        dsimp only [originalDeflatedD,p,H]
        ac_rfl
      _ = _ := by rw [←C_mul,mul_inv_cancel₀ (by norm_num : (132:K)≠0),C_1,one_mul]
  refine ⟨F,p,fd,pd,?_,?_⟩
  · rw [commonNormalizedNumerator,pRep,←rep,add_comm,sub_add_cancel]
  · intro x xj
    rw [eval_mul,eval_X,reads x (sub xj)]
    change x*(if x∈J then v x/x else num.eval x/q.eval x)=v x
    rw [ite_eq_left xj,mul_comm,div_mul_cancel₀ _ (nonzero x xj)]

#print axioms common_normalized_numerator_cleared
#print axioms common_normalized_numerator_surjective
end
end RKResearch.Certified.Graded.ERK12
end
